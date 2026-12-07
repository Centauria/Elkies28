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
/-- Fully split scalar CSR row 139046, above 382703. -/
theorem row_139046 : ordinaryPi (FullData.A.row (139046 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 382703) := ⟨Elkies28.K28Q037.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139046 : Fin 149155) 382703
    Elkies28.K28Q037.datum235.translatedRoot Elkies28.K28Q037.datum236.translatedRoot Elkies28.K28Q037.datum237.translatedRoot
    Elkies28.K28Q037.datum235.exponent Elkies28.K28Q037.datum236.exponent Elkies28.K28Q037.datum237.exponent
    Elkies28.K28Q037.datum235.root Elkies28.K28Q037.datum236.root Elkies28.K28Q037.datum237.root
    32452 32453 32454
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum235 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum235 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32452, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum236 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum236 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32453, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum237 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum237 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32454, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139046) =
      [(32452, 2), (32453, 2), (32454, 2)])

/-- Fully split scalar CSR row 139047, above 383081. -/
theorem row_139047 : ordinaryPi (FullData.A.row (139047 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383081) := ⟨Elkies28.K28Q037.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139047 : Fin 149155) 383081
    Elkies28.K28Q037.datum256.translatedRoot Elkies28.K28Q037.datum257.translatedRoot Elkies28.K28Q037.datum258.translatedRoot
    Elkies28.K28Q037.datum256.exponent Elkies28.K28Q037.datum257.exponent Elkies28.K28Q037.datum258.exponent
    Elkies28.K28Q037.datum256.root Elkies28.K28Q037.datum257.root Elkies28.K28Q037.datum258.root
    32473 32474 32475
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum256 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum256 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32473, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum257 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum257 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum258 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum258 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32475, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139047) =
      [(32473, 2), (32474, 2), (32475, 2)])

/-- Fully split scalar CSR row 139048, above 383153. -/
theorem row_139048 : ordinaryPi (FullData.A.row (139048 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383153) := ⟨Elkies28.K28Q037.datum262.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139048 : Fin 149155) 383153
    Elkies28.K28Q037.datum262.translatedRoot Elkies28.K28Q037.datum263.translatedRoot Elkies28.K28Q037.datum264.translatedRoot
    Elkies28.K28Q037.datum262.exponent Elkies28.K28Q037.datum263.exponent Elkies28.K28Q037.datum264.exponent
    Elkies28.K28Q037.datum262.root Elkies28.K28Q037.datum263.root Elkies28.K28Q037.datum264.root
    32479 32480 32481
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum262 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum262 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum263 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum263 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32480, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum264 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum264 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32481, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139048) =
      [(32479, 2), (32480, 2), (32481, 2)])

/-- Fully split scalar CSR row 139049, above 383179. -/
theorem row_139049 : ordinaryPi (FullData.A.row (139049 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383179) := ⟨Elkies28.K28Q037.datum265.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139049 : Fin 149155) 383179
    Elkies28.K28Q037.datum265.translatedRoot Elkies28.K28Q037.datum266.translatedRoot Elkies28.K28Q037.datum267.translatedRoot
    Elkies28.K28Q037.datum265.exponent Elkies28.K28Q037.datum266.exponent Elkies28.K28Q037.datum267.exponent
    Elkies28.K28Q037.datum265.root Elkies28.K28Q037.datum266.root Elkies28.K28Q037.datum267.root
    32482 32483 32484
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum265 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum265 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum266 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum266 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32483, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum267 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum267 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32484, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139049) =
      [(32482, 2), (32483, 2), (32484, 2)])

/-- Fully split scalar CSR row 139050, above 383267. -/
theorem row_139050 : ordinaryPi (FullData.A.row (139050 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383267) := ⟨Elkies28.K28Q037.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139050 : Fin 149155) 383267
    Elkies28.K28Q037.datum269.translatedRoot Elkies28.K28Q037.datum270.translatedRoot Elkies28.K28Q037.datum271.translatedRoot
    Elkies28.K28Q037.datum269.exponent Elkies28.K28Q037.datum270.exponent Elkies28.K28Q037.datum271.exponent
    Elkies28.K28Q037.datum269.root Elkies28.K28Q037.datum270.root Elkies28.K28Q037.datum271.root
    32486 32487 32488
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum269 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum269 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum270 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum270 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum270 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum271 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum271 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32488, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139050) =
      [(32486, 2), (32487, 2), (32488, 2)])

/-- Fully split scalar CSR row 139051, above 383303. -/
theorem row_139051 : ordinaryPi (FullData.A.row (139051 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383303) := ⟨Elkies28.K28Q037.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139051 : Fin 149155) 383303
    Elkies28.K28Q037.datum274.translatedRoot Elkies28.K28Q037.datum275.translatedRoot Elkies28.K28Q037.datum276.translatedRoot
    Elkies28.K28Q037.datum274.exponent Elkies28.K28Q037.datum275.exponent Elkies28.K28Q037.datum276.exponent
    Elkies28.K28Q037.datum274.root Elkies28.K28Q037.datum275.root Elkies28.K28Q037.datum276.root
    32491 32492 32493
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum274 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum274 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32491, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum275 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum275 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32492, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum276 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum276 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32493, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139051) =
      [(32491, 2), (32492, 2), (32493, 2)])

/-- Fully split scalar CSR row 139052, above 383347. -/
theorem row_139052 : ordinaryPi (FullData.A.row (139052 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383347) := ⟨Elkies28.K28Q037.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139052 : Fin 149155) 383347
    Elkies28.K28Q037.datum277.translatedRoot Elkies28.K28Q037.datum278.translatedRoot Elkies28.K28Q037.datum279.translatedRoot
    Elkies28.K28Q037.datum277.exponent Elkies28.K28Q037.datum278.exponent Elkies28.K28Q037.datum279.exponent
    Elkies28.K28Q037.datum277.root Elkies28.K28Q037.datum278.root Elkies28.K28Q037.datum279.root
    32494 32495 32496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum277 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum277 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum278 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum278 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum279 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum279 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139052) =
      [(32494, 2), (32495, 2), (32496, 2)])

/-- Fully split scalar CSR row 139053, above 383371. -/
theorem row_139053 : ordinaryPi (FullData.A.row (139053 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383371) := ⟨Elkies28.K28Q037.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139053 : Fin 149155) 383371
    Elkies28.K28Q037.datum280.translatedRoot Elkies28.K28Q037.datum281.translatedRoot Elkies28.K28Q037.datum282.translatedRoot
    Elkies28.K28Q037.datum280.exponent Elkies28.K28Q037.datum281.exponent Elkies28.K28Q037.datum282.exponent
    Elkies28.K28Q037.datum280.root Elkies28.K28Q037.datum281.root Elkies28.K28Q037.datum282.root
    32497 32498 32499
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum280 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum280 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32497, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum281 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum281 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum282 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum282 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32499, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139053) =
      [(32497, 2), (32498, 2), (32499, 2)])

/-- Fully split scalar CSR row 139054, above 383527. -/
theorem row_139054 : ordinaryPi (FullData.A.row (139054 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383527) := ⟨Elkies28.K28Q037.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139054 : Fin 149155) 383527
    Elkies28.K28Q037.datum290.translatedRoot Elkies28.K28Q037.datum291.translatedRoot Elkies28.K28Q037.datum292.translatedRoot
    Elkies28.K28Q037.datum290.exponent Elkies28.K28Q037.datum291.exponent Elkies28.K28Q037.datum292.exponent
    Elkies28.K28Q037.datum290.root Elkies28.K28Q037.datum291.root Elkies28.K28Q037.datum292.root
    32507 32508 32509
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum290 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum290 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32507, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum291 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum291 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum292 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum292 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32509, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139054) =
      [(32507, 2), (32508, 2), (32509, 2)])

/-- Fully split scalar CSR row 139055, above 383573. -/
theorem row_139055 : ordinaryPi (FullData.A.row (139055 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383573) := ⟨Elkies28.K28Q037.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139055 : Fin 149155) 383573
    Elkies28.K28Q037.datum294.translatedRoot Elkies28.K28Q037.datum295.translatedRoot Elkies28.K28Q037.datum296.translatedRoot
    Elkies28.K28Q037.datum294.exponent Elkies28.K28Q037.datum295.exponent Elkies28.K28Q037.datum296.exponent
    Elkies28.K28Q037.datum294.root Elkies28.K28Q037.datum295.root Elkies28.K28Q037.datum296.root
    32511 32512 32513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum294 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum294 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum295 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum295 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum296 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum296 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139055) =
      [(32511, 2), (32512, 2), (32513, 2)])

/-- Fully split scalar CSR row 139056, above 383791. -/
theorem row_139056 : ordinaryPi (FullData.A.row (139056 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383791) := ⟨Elkies28.K28Q037.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139056 : Fin 149155) 383791
    Elkies28.K28Q037.datum306.translatedRoot Elkies28.K28Q037.datum307.translatedRoot Elkies28.K28Q037.datum308.translatedRoot
    Elkies28.K28Q037.datum306.exponent Elkies28.K28Q037.datum307.exponent Elkies28.K28Q037.datum308.exponent
    Elkies28.K28Q037.datum306.root Elkies28.K28Q037.datum307.root Elkies28.K28Q037.datum308.root
    32523 32524 32525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum306 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum306 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum307 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum307 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum308 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum308 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139056) =
      [(32523, 2), (32524, 2), (32525, 2)])

/-- Fully split scalar CSR row 139057, above 383917. -/
theorem row_139057 : ordinaryPi (FullData.A.row (139057 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 383917) := ⟨Elkies28.K28Q037.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139057 : Fin 149155) 383917
    Elkies28.K28Q037.datum313.translatedRoot Elkies28.K28Q037.datum314.translatedRoot Elkies28.K28Q037.datum315.translatedRoot
    Elkies28.K28Q037.datum313.exponent Elkies28.K28Q037.datum314.exponent Elkies28.K28Q037.datum315.exponent
    Elkies28.K28Q037.datum313.root Elkies28.K28Q037.datum314.root Elkies28.K28Q037.datum315.root
    32530 32531 32532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum313 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum313 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum314 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum314 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum315 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum315 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139057) =
      [(32530, 2), (32531, 2), (32532, 2)])

/-- Fully split scalar CSR row 139058, above 384079. -/
theorem row_139058 : ordinaryPi (FullData.A.row (139058 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384079) := ⟨Elkies28.K28Q037.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139058 : Fin 149155) 384079
    Elkies28.K28Q037.datum326.translatedRoot Elkies28.K28Q037.datum327.translatedRoot Elkies28.K28Q037.datum328.translatedRoot
    Elkies28.K28Q037.datum326.exponent Elkies28.K28Q037.datum327.exponent Elkies28.K28Q037.datum328.exponent
    Elkies28.K28Q037.datum326.root Elkies28.K28Q037.datum327.root Elkies28.K28Q037.datum328.root
    32543 32544 32545
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum326 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum326 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum327 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum327 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum328 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum328 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32545, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139058) =
      [(32543, 2), (32544, 2), (32545, 2)])

/-- Fully split scalar CSR row 139059, above 384089. -/
theorem row_139059 : ordinaryPi (FullData.A.row (139059 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384089) := ⟨Elkies28.K28Q037.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139059 : Fin 149155) 384089
    Elkies28.K28Q037.datum329.translatedRoot Elkies28.K28Q037.datum330.translatedRoot Elkies28.K28Q037.datum331.translatedRoot
    Elkies28.K28Q037.datum329.exponent Elkies28.K28Q037.datum330.exponent Elkies28.K28Q037.datum331.exponent
    Elkies28.K28Q037.datum329.root Elkies28.K28Q037.datum330.root Elkies28.K28Q037.datum331.root
    32546 32547 32548
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum329 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum329 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum330 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum330 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum331 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum331 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32548, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139059) =
      [(32546, 2), (32547, 2), (32548, 2)])

/-- Fully split scalar CSR row 139060, above 384133. -/
theorem row_139060 : ordinaryPi (FullData.A.row (139060 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384133) := ⟨Elkies28.K28Q037.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139060 : Fin 149155) 384133
    Elkies28.K28Q037.datum332.translatedRoot Elkies28.K28Q037.datum333.translatedRoot Elkies28.K28Q037.datum334.translatedRoot
    Elkies28.K28Q037.datum332.exponent Elkies28.K28Q037.datum333.exponent Elkies28.K28Q037.datum334.exponent
    Elkies28.K28Q037.datum332.root Elkies28.K28Q037.datum333.root Elkies28.K28Q037.datum334.root
    32549 32550 32551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum332 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum332 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum333 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum333 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum334 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum334 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139060) =
      [(32549, 2), (32550, 2), (32551, 2)])

/-- Fully split scalar CSR row 139061, above 384143. -/
theorem row_139061 : ordinaryPi (FullData.A.row (139061 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384143) := ⟨Elkies28.K28Q037.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139061 : Fin 149155) 384143
    Elkies28.K28Q037.datum335.translatedRoot Elkies28.K28Q037.datum336.translatedRoot Elkies28.K28Q037.datum337.translatedRoot
    Elkies28.K28Q037.datum335.exponent Elkies28.K28Q037.datum336.exponent Elkies28.K28Q037.datum337.exponent
    Elkies28.K28Q037.datum335.root Elkies28.K28Q037.datum336.root Elkies28.K28Q037.datum337.root
    32552 32553 32554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum335 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum335 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum336 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum336 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum337 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum337 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139061) =
      [(32552, 2), (32553, 2), (32554, 2)])

/-- Fully split scalar CSR row 139062, above 384187. -/
theorem row_139062 : ordinaryPi (FullData.A.row (139062 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384187) := ⟨Elkies28.K28Q037.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139062 : Fin 149155) 384187
    Elkies28.K28Q037.datum341.translatedRoot Elkies28.K28Q037.datum342.translatedRoot Elkies28.K28Q037.datum343.translatedRoot
    Elkies28.K28Q037.datum341.exponent Elkies28.K28Q037.datum342.exponent Elkies28.K28Q037.datum343.exponent
    Elkies28.K28Q037.datum341.root Elkies28.K28Q037.datum342.root Elkies28.K28Q037.datum343.root
    32558 32559 32560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum341 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum341 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum342 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum342 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum343 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum343 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139062) =
      [(32558, 2), (32559, 2), (32560, 2)])

/-- Fully split scalar CSR row 139063, above 384203. -/
theorem row_139063 : ordinaryPi (FullData.A.row (139063 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384203) := ⟨Elkies28.K28Q037.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139063 : Fin 149155) 384203
    Elkies28.K28Q037.datum344.translatedRoot Elkies28.K28Q037.datum345.translatedRoot Elkies28.K28Q037.datum346.translatedRoot
    Elkies28.K28Q037.datum344.exponent Elkies28.K28Q037.datum345.exponent Elkies28.K28Q037.datum346.exponent
    Elkies28.K28Q037.datum344.root Elkies28.K28Q037.datum345.root Elkies28.K28Q037.datum346.root
    32561 32562 32563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum344 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum344 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum345 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum345 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum346 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum346 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139063) =
      [(32561, 2), (32562, 2), (32563, 2)])

/-- Fully split scalar CSR row 139064, above 384289. -/
theorem row_139064 : ordinaryPi (FullData.A.row (139064 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384289) := ⟨Elkies28.K28Q037.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139064 : Fin 149155) 384289
    Elkies28.K28Q037.datum353.translatedRoot Elkies28.K28Q037.datum354.translatedRoot Elkies28.K28Q037.datum355.translatedRoot
    Elkies28.K28Q037.datum353.exponent Elkies28.K28Q037.datum354.exponent Elkies28.K28Q037.datum355.exponent
    Elkies28.K28Q037.datum353.root Elkies28.K28Q037.datum354.root Elkies28.K28Q037.datum355.root
    32570 32571 32572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum353 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum353 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum354 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum354 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum355 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum355 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139064) =
      [(32570, 2), (32571, 2), (32572, 2)])

/-- Fully split scalar CSR row 139065, above 384383. -/
theorem row_139065 : ordinaryPi (FullData.A.row (139065 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384383) := ⟨Elkies28.K28Q037.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139065 : Fin 149155) 384383
    Elkies28.K28Q037.datum363.translatedRoot Elkies28.K28Q037.datum364.translatedRoot Elkies28.K28Q037.datum365.translatedRoot
    Elkies28.K28Q037.datum363.exponent Elkies28.K28Q037.datum364.exponent Elkies28.K28Q037.datum365.exponent
    Elkies28.K28Q037.datum363.root Elkies28.K28Q037.datum364.root Elkies28.K28Q037.datum365.root
    32580 32581 32582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum363 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum363 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum364 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum364 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum365 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum365 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139065) =
      [(32580, 2), (32581, 2), (32582, 2)])

/-- Fully split scalar CSR row 139066, above 384547. -/
theorem row_139066 : ordinaryPi (FullData.A.row (139066 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384547) := ⟨Elkies28.K28Q037.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139066 : Fin 149155) 384547
    Elkies28.K28Q037.datum374.translatedRoot Elkies28.K28Q037.datum375.translatedRoot Elkies28.K28Q037.datum376.translatedRoot
    Elkies28.K28Q037.datum374.exponent Elkies28.K28Q037.datum375.exponent Elkies28.K28Q037.datum376.exponent
    Elkies28.K28Q037.datum374.root Elkies28.K28Q037.datum375.root Elkies28.K28Q037.datum376.root
    32591 32592 32593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum374 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum374 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum375 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum375 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum376 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum376 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139066) =
      [(32591, 2), (32592, 2), (32593, 2)])

/-- Fully split scalar CSR row 139067, above 384673. -/
theorem row_139067 : ordinaryPi (FullData.A.row (139067 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384673) := ⟨Elkies28.K28Q037.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139067 : Fin 149155) 384673
    Elkies28.K28Q037.datum381.translatedRoot Elkies28.K28Q037.datum382.translatedRoot Elkies28.K28Q037.datum383.translatedRoot
    Elkies28.K28Q037.datum381.exponent Elkies28.K28Q037.datum382.exponent Elkies28.K28Q037.datum383.exponent
    Elkies28.K28Q037.datum381.root Elkies28.K28Q037.datum382.root Elkies28.K28Q037.datum383.root
    32598 32599 32600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum381 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum381 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum382 ∈ Elkies28.K28C162.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum382 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum383 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum383 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139067) =
      [(32598, 2), (32599, 2), (32600, 2)])

/-- Fully split scalar CSR row 139068, above 384701. -/
theorem row_139068 : ordinaryPi (FullData.A.row (139068 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384701) := ⟨Elkies28.K28Q037.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139068 : Fin 149155) 384701
    Elkies28.K28Q037.datum385.translatedRoot Elkies28.K28Q037.datum386.translatedRoot Elkies28.K28Q037.datum387.translatedRoot
    Elkies28.K28Q037.datum385.exponent Elkies28.K28Q037.datum386.exponent Elkies28.K28Q037.datum387.exponent
    Elkies28.K28Q037.datum385.root Elkies28.K28Q037.datum386.root Elkies28.K28Q037.datum387.root
    32602 32603 32604
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum385 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum385 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32602, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum386 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum386 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum387 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum387 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32604, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139068) =
      [(32602, 2), (32603, 2), (32604, 2)])

/-- Fully split scalar CSR row 139069, above 384913. -/
theorem row_139069 : ordinaryPi (FullData.A.row (139069 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 384913) := ⟨Elkies28.K28Q037.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139069 : Fin 149155) 384913
    Elkies28.K28Q037.datum398.translatedRoot Elkies28.K28Q037.datum399.translatedRoot Elkies28.K28Q038.datum000.translatedRoot
    Elkies28.K28Q037.datum398.exponent Elkies28.K28Q037.datum399.exponent Elkies28.K28Q038.datum000.exponent
    Elkies28.K28Q037.datum398.root Elkies28.K28Q037.datum399.root Elkies28.K28Q038.datum000.root
    32615 32616 32617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum398 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum398 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum399 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum399 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum000 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum000 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139069) =
      [(32615, 2), (32616, 2), (32617, 2)])

/-- Fully split scalar CSR row 139070, above 385039. -/
theorem row_139070 : ordinaryPi (FullData.A.row (139070 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385039) := ⟨Elkies28.K28Q038.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139070 : Fin 149155) 385039
    Elkies28.K28Q038.datum003.translatedRoot Elkies28.K28Q038.datum004.translatedRoot Elkies28.K28Q038.datum005.translatedRoot
    Elkies28.K28Q038.datum003.exponent Elkies28.K28Q038.datum004.exponent Elkies28.K28Q038.datum005.exponent
    Elkies28.K28Q038.datum003.root Elkies28.K28Q038.datum004.root Elkies28.K28Q038.datum005.root
    32620 32621 32622
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum003 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum003 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32620, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum004 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum004 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum005 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum005 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32622, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139070) =
      [(32620, 2), (32621, 2), (32622, 2)])

/-- Fully split scalar CSR row 139071, above 385069. -/
theorem row_139071 : ordinaryPi (FullData.A.row (139071 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385069) := ⟨Elkies28.K28Q038.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139071 : Fin 149155) 385069
    Elkies28.K28Q038.datum007.translatedRoot Elkies28.K28Q038.datum008.translatedRoot Elkies28.K28Q038.datum009.translatedRoot
    Elkies28.K28Q038.datum007.exponent Elkies28.K28Q038.datum008.exponent Elkies28.K28Q038.datum009.exponent
    Elkies28.K28Q038.datum007.root Elkies28.K28Q038.datum008.root Elkies28.K28Q038.datum009.root
    32624 32625 32626
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum007 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum007 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32624, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum008 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum008 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum009 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum009 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32626, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139071) =
      [(32624, 2), (32625, 2), (32626, 2)])

/-- Fully split scalar CSR row 139072, above 385079. -/
theorem row_139072 : ordinaryPi (FullData.A.row (139072 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385079) := ⟨Elkies28.K28Q038.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139072 : Fin 149155) 385079
    Elkies28.K28Q038.datum010.translatedRoot Elkies28.K28Q038.datum011.translatedRoot Elkies28.K28Q038.datum012.translatedRoot
    Elkies28.K28Q038.datum010.exponent Elkies28.K28Q038.datum011.exponent Elkies28.K28Q038.datum012.exponent
    Elkies28.K28Q038.datum010.root Elkies28.K28Q038.datum011.root Elkies28.K28Q038.datum012.root
    32627 32628 32629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum010 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum010 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum011 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum011 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum012 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum012 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139072) =
      [(32627, 2), (32628, 2), (32629, 2)])

/-- Fully split scalar CSR row 139073, above 385153. -/
theorem row_139073 : ordinaryPi (FullData.A.row (139073 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385153) := ⟨Elkies28.K28Q038.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139073 : Fin 149155) 385153
    Elkies28.K28Q038.datum016.translatedRoot Elkies28.K28Q038.datum017.translatedRoot Elkies28.K28Q038.datum018.translatedRoot
    Elkies28.K28Q038.datum016.exponent Elkies28.K28Q038.datum017.exponent Elkies28.K28Q038.datum018.exponent
    Elkies28.K28Q038.datum016.root Elkies28.K28Q038.datum017.root Elkies28.K28Q038.datum018.root
    32633 32634 32635
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum016 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum016 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32633, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum017 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum017 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum018 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum018 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32635, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139073) =
      [(32633, 2), (32634, 2), (32635, 2)])

/-- Fully split scalar CSR row 139074, above 385159. -/
theorem row_139074 : ordinaryPi (FullData.A.row (139074 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385159) := ⟨Elkies28.K28Q038.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139074 : Fin 149155) 385159
    Elkies28.K28Q038.datum019.translatedRoot Elkies28.K28Q038.datum020.translatedRoot Elkies28.K28Q038.datum021.translatedRoot
    Elkies28.K28Q038.datum019.exponent Elkies28.K28Q038.datum020.exponent Elkies28.K28Q038.datum021.exponent
    Elkies28.K28Q038.datum019.root Elkies28.K28Q038.datum020.root Elkies28.K28Q038.datum021.root
    32636 32637 32638
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum019 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum019 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32636, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum020 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum020 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32637, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum021 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum021 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32638, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139074) =
      [(32636, 2), (32637, 2), (32638, 2)])

/-- Fully split scalar CSR row 139075, above 385279. -/
theorem row_139075 : ordinaryPi (FullData.A.row (139075 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385279) := ⟨Elkies28.K28Q038.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139075 : Fin 149155) 385279
    Elkies28.K28Q038.datum025.translatedRoot Elkies28.K28Q038.datum026.translatedRoot Elkies28.K28Q038.datum027.translatedRoot
    Elkies28.K28Q038.datum025.exponent Elkies28.K28Q038.datum026.exponent Elkies28.K28Q038.datum027.exponent
    Elkies28.K28Q038.datum025.root Elkies28.K28Q038.datum026.root Elkies28.K28Q038.datum027.root
    32642 32643 32644
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum025 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum025 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum026 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum026 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum026 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum027 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum027 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum027 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32644, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139075) =
      [(32642, 2), (32643, 2), (32644, 2)])

/-- Fully split scalar CSR row 139076, above 385433. -/
theorem row_139076 : ordinaryPi (FullData.A.row (139076 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385433) := ⟨Elkies28.K28Q038.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139076 : Fin 149155) 385433
    Elkies28.K28Q038.datum035.translatedRoot Elkies28.K28Q038.datum036.translatedRoot Elkies28.K28Q038.datum037.translatedRoot
    Elkies28.K28Q038.datum035.exponent Elkies28.K28Q038.datum036.exponent Elkies28.K28Q038.datum037.exponent
    Elkies28.K28Q038.datum035.root Elkies28.K28Q038.datum036.root Elkies28.K28Q038.datum037.root
    32652 32653 32654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum035 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum035 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum036 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum036 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum037 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum037 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139076) =
      [(32652, 2), (32653, 2), (32654, 2)])

/-- Fully split scalar CSR row 139077, above 385621. -/
theorem row_139077 : ordinaryPi (FullData.A.row (139077 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385621) := ⟨Elkies28.K28Q038.datum046.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139077 : Fin 149155) 385621
    Elkies28.K28Q038.datum046.translatedRoot Elkies28.K28Q038.datum047.translatedRoot Elkies28.K28Q038.datum048.translatedRoot
    Elkies28.K28Q038.datum046.exponent Elkies28.K28Q038.datum047.exponent Elkies28.K28Q038.datum048.exponent
    Elkies28.K28Q038.datum046.root Elkies28.K28Q038.datum047.root Elkies28.K28Q038.datum048.root
    32663 32664 32665
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum046 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum046 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32663, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum047 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum047 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum048 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum048 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32665, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139077) =
      [(32663, 2), (32664, 2), (32665, 2)])

/-- Fully split scalar CSR row 139078, above 385657. -/
theorem row_139078 : ordinaryPi (FullData.A.row (139078 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385657) := ⟨Elkies28.K28Q038.datum050.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139078 : Fin 149155) 385657
    Elkies28.K28Q038.datum050.translatedRoot Elkies28.K28Q038.datum051.translatedRoot Elkies28.K28Q038.datum052.translatedRoot
    Elkies28.K28Q038.datum050.exponent Elkies28.K28Q038.datum051.exponent Elkies28.K28Q038.datum052.exponent
    Elkies28.K28Q038.datum050.root Elkies28.K28Q038.datum051.root Elkies28.K28Q038.datum052.root
    32667 32668 32669
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum050 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum050 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32667, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum051 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum051 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum051 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum052 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum052 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum052 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32669, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139078) =
      [(32667, 2), (32668, 2), (32669, 2)])

/-- Fully split scalar CSR row 139079, above 385661. -/
theorem row_139079 : ordinaryPi (FullData.A.row (139079 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385661) := ⟨Elkies28.K28Q038.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139079 : Fin 149155) 385661
    Elkies28.K28Q038.datum053.translatedRoot Elkies28.K28Q038.datum054.translatedRoot Elkies28.K28Q038.datum055.translatedRoot
    Elkies28.K28Q038.datum053.exponent Elkies28.K28Q038.datum054.exponent Elkies28.K28Q038.datum055.exponent
    Elkies28.K28Q038.datum053.root Elkies28.K28Q038.datum054.root Elkies28.K28Q038.datum055.root
    32670 32671 32672
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum053 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum053 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum054 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum054 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum055 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum055 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32672, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139079) =
      [(32670, 2), (32671, 2), (32672, 2)])

/-- Fully split scalar CSR row 139080, above 385837. -/
theorem row_139080 : ordinaryPi (FullData.A.row (139080 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385837) := ⟨Elkies28.K28Q038.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139080 : Fin 149155) 385837
    Elkies28.K28Q038.datum064.translatedRoot Elkies28.K28Q038.datum065.translatedRoot Elkies28.K28Q038.datum066.translatedRoot
    Elkies28.K28Q038.datum064.exponent Elkies28.K28Q038.datum065.exponent Elkies28.K28Q038.datum066.exponent
    Elkies28.K28Q038.datum064.root Elkies28.K28Q038.datum065.root Elkies28.K28Q038.datum066.root
    32681 32682 32683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum064 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum064 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum064 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum065 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum065 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum065 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum066 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum066 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum066 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139080) =
      [(32681, 2), (32682, 2), (32683, 2)])

/-- Fully split scalar CSR row 139081, above 385859. -/
theorem row_139081 : ordinaryPi (FullData.A.row (139081 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385859) := ⟨Elkies28.K28Q038.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139081 : Fin 149155) 385859
    Elkies28.K28Q038.datum068.translatedRoot Elkies28.K28Q038.datum069.translatedRoot Elkies28.K28Q038.datum070.translatedRoot
    Elkies28.K28Q038.datum068.exponent Elkies28.K28Q038.datum069.exponent Elkies28.K28Q038.datum070.exponent
    Elkies28.K28Q038.datum068.root Elkies28.K28Q038.datum069.root Elkies28.K28Q038.datum070.root
    32685 32686 32687
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum068 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum068 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32685, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum069 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum069 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum070 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum070 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32687, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139081) =
      [(32685, 2), (32686, 2), (32687, 2)])

/-- Fully split scalar CSR row 139082, above 385991. -/
theorem row_139082 : ordinaryPi (FullData.A.row (139082 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 385991) := ⟨Elkies28.K28Q038.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139082 : Fin 149155) 385991
    Elkies28.K28Q038.datum076.translatedRoot Elkies28.K28Q038.datum077.translatedRoot Elkies28.K28Q038.datum078.translatedRoot
    Elkies28.K28Q038.datum076.exponent Elkies28.K28Q038.datum077.exponent Elkies28.K28Q038.datum078.exponent
    Elkies28.K28Q038.datum076.root Elkies28.K28Q038.datum077.root Elkies28.K28Q038.datum078.root
    32693 32694 32695
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum076 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum076 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32693, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum077 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum077 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum078 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum078 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32695, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139082) =
      [(32693, 2), (32694, 2), (32695, 2)])

/-- Fully split scalar CSR row 139083, above 386039. -/
theorem row_139083 : ordinaryPi (FullData.A.row (139083 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386039) := ⟨Elkies28.K28Q038.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139083 : Fin 149155) 386039
    Elkies28.K28Q038.datum079.translatedRoot Elkies28.K28Q038.datum080.translatedRoot Elkies28.K28Q038.datum081.translatedRoot
    Elkies28.K28Q038.datum079.exponent Elkies28.K28Q038.datum080.exponent Elkies28.K28Q038.datum081.exponent
    Elkies28.K28Q038.datum079.root Elkies28.K28Q038.datum080.root Elkies28.K28Q038.datum081.root
    32696 32697 32698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum079 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum079 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum080 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum080 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum081 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum081 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139083) =
      [(32696, 2), (32697, 2), (32698, 2)])

/-- Fully split scalar CSR row 139084, above 386041. -/
theorem row_139084 : ordinaryPi (FullData.A.row (139084 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386041) := ⟨Elkies28.K28Q038.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139084 : Fin 149155) 386041
    Elkies28.K28Q038.datum082.translatedRoot Elkies28.K28Q038.datum083.translatedRoot Elkies28.K28Q038.datum084.translatedRoot
    Elkies28.K28Q038.datum082.exponent Elkies28.K28Q038.datum083.exponent Elkies28.K28Q038.datum084.exponent
    Elkies28.K28Q038.datum082.root Elkies28.K28Q038.datum083.root Elkies28.K28Q038.datum084.root
    32699 32700 32701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum082 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum082 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum082 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum083 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum083 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum084 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum084 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139084) =
      [(32699, 2), (32700, 2), (32701, 2)])

/-- Fully split scalar CSR row 139085, above 386119. -/
theorem row_139085 : ordinaryPi (FullData.A.row (139085 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386119) := ⟨Elkies28.K28Q038.datum089.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139085 : Fin 149155) 386119
    Elkies28.K28Q038.datum089.translatedRoot Elkies28.K28Q038.datum090.translatedRoot Elkies28.K28Q038.datum091.translatedRoot
    Elkies28.K28Q038.datum089.exponent Elkies28.K28Q038.datum090.exponent Elkies28.K28Q038.datum091.exponent
    Elkies28.K28Q038.datum089.root Elkies28.K28Q038.datum090.root Elkies28.K28Q038.datum091.root
    32706 32707 32708
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum089 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum089 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum090 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum090 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32707, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum091 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum091 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32708, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139085) =
      [(32706, 2), (32707, 2), (32708, 2)])

/-- Fully split scalar CSR row 139086, above 386237. -/
theorem row_139086 : ordinaryPi (FullData.A.row (139086 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386237) := ⟨Elkies28.K28Q038.datum097.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139086 : Fin 149155) 386237
    Elkies28.K28Q038.datum097.translatedRoot Elkies28.K28Q038.datum098.translatedRoot Elkies28.K28Q038.datum099.translatedRoot
    Elkies28.K28Q038.datum097.exponent Elkies28.K28Q038.datum098.exponent Elkies28.K28Q038.datum099.exponent
    Elkies28.K28Q038.datum097.root Elkies28.K28Q038.datum098.root Elkies28.K28Q038.datum099.root
    32714 32715 32716
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum097 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum097 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum098 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum098 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum099 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum099 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum099 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32716, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139086) =
      [(32714, 2), (32715, 2), (32716, 2)])

/-- Fully split scalar CSR row 139087, above 386299. -/
theorem row_139087 : ordinaryPi (FullData.A.row (139087 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386299) := ⟨Elkies28.K28Q038.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139087 : Fin 149155) 386299
    Elkies28.K28Q038.datum103.translatedRoot Elkies28.K28Q038.datum104.translatedRoot Elkies28.K28Q038.datum105.translatedRoot
    Elkies28.K28Q038.datum103.exponent Elkies28.K28Q038.datum104.exponent Elkies28.K28Q038.datum105.exponent
    Elkies28.K28Q038.datum103.root Elkies28.K28Q038.datum104.root Elkies28.K28Q038.datum105.root
    32720 32721 32722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum103 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum103 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum104 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum104 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum105 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum105 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139087) =
      [(32720, 2), (32721, 2), (32722, 2)])

/-- Fully split scalar CSR row 139088, above 386333. -/
theorem row_139088 : ordinaryPi (FullData.A.row (139088 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386333) := ⟨Elkies28.K28Q038.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139088 : Fin 149155) 386333
    Elkies28.K28Q038.datum106.translatedRoot Elkies28.K28Q038.datum107.translatedRoot Elkies28.K28Q038.datum108.translatedRoot
    Elkies28.K28Q038.datum106.exponent Elkies28.K28Q038.datum107.exponent Elkies28.K28Q038.datum108.exponent
    Elkies28.K28Q038.datum106.root Elkies28.K28Q038.datum107.root Elkies28.K28Q038.datum108.root
    32723 32724 32725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum106 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum106 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum107 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum107 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum108 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum108 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139088) =
      [(32723, 2), (32724, 2), (32725, 2)])

/-- Fully split scalar CSR row 139089, above 386339. -/
theorem row_139089 : ordinaryPi (FullData.A.row (139089 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386339) := ⟨Elkies28.K28Q038.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139089 : Fin 149155) 386339
    Elkies28.K28Q038.datum109.translatedRoot Elkies28.K28Q038.datum110.translatedRoot Elkies28.K28Q038.datum111.translatedRoot
    Elkies28.K28Q038.datum109.exponent Elkies28.K28Q038.datum110.exponent Elkies28.K28Q038.datum111.exponent
    Elkies28.K28Q038.datum109.root Elkies28.K28Q038.datum110.root Elkies28.K28Q038.datum111.root
    32726 32727 32728
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum109 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum109 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum109 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum110 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum110 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum110 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum111 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum111 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum111 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32728, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139089) =
      [(32726, 2), (32727, 2), (32728, 2)])

/-- Fully split scalar CSR row 139090, above 386383. -/
theorem row_139090 : ordinaryPi (FullData.A.row (139090 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386383) := ⟨Elkies28.K28Q038.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139090 : Fin 149155) 386383
    Elkies28.K28Q038.datum114.translatedRoot Elkies28.K28Q038.datum115.translatedRoot Elkies28.K28Q038.datum116.translatedRoot
    Elkies28.K28Q038.datum114.exponent Elkies28.K28Q038.datum115.exponent Elkies28.K28Q038.datum116.exponent
    Elkies28.K28Q038.datum114.root Elkies28.K28Q038.datum115.root Elkies28.K28Q038.datum116.root
    32731 32732 32733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum114 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum114 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum115 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum115 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum116 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum116 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139090) =
      [(32731, 2), (32732, 2), (32733, 2)])

/-- Fully split scalar CSR row 139091, above 386431. -/
theorem row_139091 : ordinaryPi (FullData.A.row (139091 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386431) := ⟨Elkies28.K28Q038.datum120.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139091 : Fin 149155) 386431
    Elkies28.K28Q038.datum120.translatedRoot Elkies28.K28Q038.datum121.translatedRoot Elkies28.K28Q038.datum122.translatedRoot
    Elkies28.K28Q038.datum120.exponent Elkies28.K28Q038.datum121.exponent Elkies28.K28Q038.datum122.exponent
    Elkies28.K28Q038.datum120.root Elkies28.K28Q038.datum121.root Elkies28.K28Q038.datum122.root
    32737 32738 32739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum120 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum120 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum120 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum121 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum121 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum121 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum122 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum122 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum122 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139091) =
      [(32737, 2), (32738, 2), (32739, 2)])

/-- Fully split scalar CSR row 139092, above 386489. -/
theorem row_139092 : ordinaryPi (FullData.A.row (139092 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386489) := ⟨Elkies28.K28Q038.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139092 : Fin 149155) 386489
    Elkies28.K28Q038.datum124.translatedRoot Elkies28.K28Q038.datum125.translatedRoot Elkies28.K28Q038.datum126.translatedRoot
    Elkies28.K28Q038.datum124.exponent Elkies28.K28Q038.datum125.exponent Elkies28.K28Q038.datum126.exponent
    Elkies28.K28Q038.datum124.root Elkies28.K28Q038.datum125.root Elkies28.K28Q038.datum126.root
    32741 32742 32743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum124 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum124 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum125 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum125 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum126 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum126 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139092) =
      [(32741, 2), (32742, 2), (32743, 2)])

/-- Fully split scalar CSR row 139093, above 386651. -/
theorem row_139093 : ordinaryPi (FullData.A.row (139093 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386651) := ⟨Elkies28.K28Q038.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139093 : Fin 149155) 386651
    Elkies28.K28Q038.datum136.translatedRoot Elkies28.K28Q038.datum137.translatedRoot Elkies28.K28Q038.datum138.translatedRoot
    Elkies28.K28Q038.datum136.exponent Elkies28.K28Q038.datum137.exponent Elkies28.K28Q038.datum138.exponent
    Elkies28.K28Q038.datum136.root Elkies28.K28Q038.datum137.root Elkies28.K28Q038.datum138.root
    32753 32754 32755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum136 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum136 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum136 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum137 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum137 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum137 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum138 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum138 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139093) =
      [(32753, 2), (32754, 2), (32755, 2)])

/-- Fully split scalar CSR row 139094, above 386693. -/
theorem row_139094 : ordinaryPi (FullData.A.row (139094 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386693) := ⟨Elkies28.K28Q038.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139094 : Fin 149155) 386693
    Elkies28.K28Q038.datum139.translatedRoot Elkies28.K28Q038.datum140.translatedRoot Elkies28.K28Q038.datum141.translatedRoot
    Elkies28.K28Q038.datum139.exponent Elkies28.K28Q038.datum140.exponent Elkies28.K28Q038.datum141.exponent
    Elkies28.K28Q038.datum139.root Elkies28.K28Q038.datum140.root Elkies28.K28Q038.datum141.root
    32756 32757 32758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum139 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum139 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum140 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum140 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum141 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum141 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139094) =
      [(32756, 2), (32757, 2), (32758, 2)])

/-- Fully split scalar CSR row 139095, above 386851. -/
theorem row_139095 : ordinaryPi (FullData.A.row (139095 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386851) := ⟨Elkies28.K28Q038.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139095 : Fin 149155) 386851
    Elkies28.K28Q038.datum147.translatedRoot Elkies28.K28Q038.datum148.translatedRoot Elkies28.K28Q038.datum149.translatedRoot
    Elkies28.K28Q038.datum147.exponent Elkies28.K28Q038.datum148.exponent Elkies28.K28Q038.datum149.exponent
    Elkies28.K28Q038.datum147.root Elkies28.K28Q038.datum148.root Elkies28.K28Q038.datum149.root
    32764 32765 32766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum147 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum147 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum148 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum148 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum149 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum149 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139095) =
      [(32764, 2), (32765, 2), (32766, 2)])

/-- Fully split scalar CSR row 139096, above 386987. -/
theorem row_139096 : ordinaryPi (FullData.A.row (139096 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 386987) := ⟨Elkies28.K28Q038.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139096 : Fin 149155) 386987
    Elkies28.K28Q038.datum152.translatedRoot Elkies28.K28Q038.datum153.translatedRoot Elkies28.K28Q038.datum154.translatedRoot
    Elkies28.K28Q038.datum152.exponent Elkies28.K28Q038.datum153.exponent Elkies28.K28Q038.datum154.exponent
    Elkies28.K28Q038.datum152.root Elkies28.K28Q038.datum153.root Elkies28.K28Q038.datum154.root
    32769 32770 32771
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum152 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum152 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32769, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum153 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum153 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32770, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum154 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum154 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32771, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139096) =
      [(32769, 2), (32770, 2), (32771, 2)])

/-- Fully split scalar CSR row 139097, above 387161. -/
theorem row_139097 : ordinaryPi (FullData.A.row (139097 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 387161) := ⟨Elkies28.K28Q038.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139097 : Fin 149155) 387161
    Elkies28.K28Q038.datum164.translatedRoot Elkies28.K28Q038.datum165.translatedRoot Elkies28.K28Q038.datum166.translatedRoot
    Elkies28.K28Q038.datum164.exponent Elkies28.K28Q038.datum165.exponent Elkies28.K28Q038.datum166.exponent
    Elkies28.K28Q038.datum164.root Elkies28.K28Q038.datum165.root Elkies28.K28Q038.datum166.root
    32781 32782 32783
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum164 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum164 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum164 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum165 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum165 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum166 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum166 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32783, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139097) =
      [(32781, 2), (32782, 2), (32783, 2)])

/-- Fully split scalar CSR row 139098, above 387253. -/
theorem row_139098 : ordinaryPi (FullData.A.row (139098 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 387253) := ⟨Elkies28.K28Q038.datum171.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139098 : Fin 149155) 387253
    Elkies28.K28Q038.datum171.translatedRoot Elkies28.K28Q038.datum172.translatedRoot Elkies28.K28Q038.datum173.translatedRoot
    Elkies28.K28Q038.datum171.exponent Elkies28.K28Q038.datum172.exponent Elkies28.K28Q038.datum173.exponent
    Elkies28.K28Q038.datum171.root Elkies28.K28Q038.datum172.root Elkies28.K28Q038.datum173.root
    32788 32789 32790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum171 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum171 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum171 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum172 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum172 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum173 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum173 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139098) =
      [(32788, 2), (32789, 2), (32790, 2)])

/-- Fully split scalar CSR row 139099, above 387341. -/
theorem row_139099 : ordinaryPi (FullData.A.row (139099 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 387341) := ⟨Elkies28.K28Q038.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139099 : Fin 149155) 387341
    Elkies28.K28Q038.datum180.translatedRoot Elkies28.K28Q038.datum181.translatedRoot Elkies28.K28Q038.datum182.translatedRoot
    Elkies28.K28Q038.datum180.exponent Elkies28.K28Q038.datum181.exponent Elkies28.K28Q038.datum182.exponent
    Elkies28.K28Q038.datum180.root Elkies28.K28Q038.datum181.root Elkies28.K28Q038.datum182.root
    32797 32798 32799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum180 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum180 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum181 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum181 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum182 ∈ Elkies28.K28C163.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum182 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139099) =
      [(32797, 2), (32798, 2), (32799, 2)])

/-- Fully split scalar CSR row 139100, above 387397. -/
theorem row_139100 : ordinaryPi (FullData.A.row (139100 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 387397) := ⟨Elkies28.K28Q038.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139100 : Fin 149155) 387397
    Elkies28.K28Q038.datum184.translatedRoot Elkies28.K28Q038.datum185.translatedRoot Elkies28.K28Q038.datum186.translatedRoot
    Elkies28.K28Q038.datum184.exponent Elkies28.K28Q038.datum185.exponent Elkies28.K28Q038.datum186.exponent
    Elkies28.K28Q038.datum184.root Elkies28.K28Q038.datum185.root Elkies28.K28Q038.datum186.root
    32801 32802 32803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum184 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum184 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum185 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum185 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum186 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum186 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum186 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139100) =
      [(32801, 2), (32802, 2), (32803, 2)])

/-- Fully split scalar CSR row 139101, above 387433. -/
theorem row_139101 : ordinaryPi (FullData.A.row (139101 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 387433) := ⟨Elkies28.K28Q038.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139101 : Fin 149155) 387433
    Elkies28.K28Q038.datum187.translatedRoot Elkies28.K28Q038.datum188.translatedRoot Elkies28.K28Q038.datum189.translatedRoot
    Elkies28.K28Q038.datum187.exponent Elkies28.K28Q038.datum188.exponent Elkies28.K28Q038.datum189.exponent
    Elkies28.K28Q038.datum187.root Elkies28.K28Q038.datum188.root Elkies28.K28Q038.datum189.root
    32804 32805 32806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum187 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum187 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum188 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum188 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum189 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum189 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139101) =
      [(32804, 2), (32805, 2), (32806, 2)])

/-- Fully split scalar CSR row 139102, above 387791. -/
theorem row_139102 : ordinaryPi (FullData.A.row (139102 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 387791) := ⟨Elkies28.K28Q038.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139102 : Fin 149155) 387791
    Elkies28.K28Q038.datum205.translatedRoot Elkies28.K28Q038.datum206.translatedRoot Elkies28.K28Q038.datum207.translatedRoot
    Elkies28.K28Q038.datum205.exponent Elkies28.K28Q038.datum206.exponent Elkies28.K28Q038.datum207.exponent
    Elkies28.K28Q038.datum205.root Elkies28.K28Q038.datum206.root Elkies28.K28Q038.datum207.root
    32822 32823 32824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum205 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum205 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum206 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum206 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum207 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum207 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139102) =
      [(32822, 2), (32823, 2), (32824, 2)])

/-- Fully split scalar CSR row 139103, above 387839. -/
theorem row_139103 : ordinaryPi (FullData.A.row (139103 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 387839) := ⟨Elkies28.K28Q038.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139103 : Fin 149155) 387839
    Elkies28.K28Q038.datum209.translatedRoot Elkies28.K28Q038.datum210.translatedRoot Elkies28.K28Q038.datum211.translatedRoot
    Elkies28.K28Q038.datum209.exponent Elkies28.K28Q038.datum210.exponent Elkies28.K28Q038.datum211.exponent
    Elkies28.K28Q038.datum209.root Elkies28.K28Q038.datum210.root Elkies28.K28Q038.datum211.root
    32826 32827 32828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum209 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum209 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum210 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum210 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum211 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum211 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139103) =
      [(32826, 2), (32827, 2), (32828, 2)])

/-- Fully split scalar CSR row 139104, above 387913. -/
theorem row_139104 : ordinaryPi (FullData.A.row (139104 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 387913) := ⟨Elkies28.K28Q038.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139104 : Fin 149155) 387913
    Elkies28.K28Q038.datum213.translatedRoot Elkies28.K28Q038.datum214.translatedRoot Elkies28.K28Q038.datum215.translatedRoot
    Elkies28.K28Q038.datum213.exponent Elkies28.K28Q038.datum214.exponent Elkies28.K28Q038.datum215.exponent
    Elkies28.K28Q038.datum213.root Elkies28.K28Q038.datum214.root Elkies28.K28Q038.datum215.root
    32830 32831 32832
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum213 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum213 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum214 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum214 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum215 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum215 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32832, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139104) =
      [(32830, 2), (32831, 2), (32832, 2)])

/-- Fully split scalar CSR row 139105, above 387917. -/
theorem row_139105 : ordinaryPi (FullData.A.row (139105 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 387917) := ⟨Elkies28.K28Q038.datum216.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139105 : Fin 149155) 387917
    Elkies28.K28Q038.datum216.translatedRoot Elkies28.K28Q038.datum217.translatedRoot Elkies28.K28Q038.datum218.translatedRoot
    Elkies28.K28Q038.datum216.exponent Elkies28.K28Q038.datum217.exponent Elkies28.K28Q038.datum218.exponent
    Elkies28.K28Q038.datum216.root Elkies28.K28Q038.datum217.root Elkies28.K28Q038.datum218.root
    32833 32834 32835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum216 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum216 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum217 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum217 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum218 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum218 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139105) =
      [(32833, 2), (32834, 2), (32835, 2)])

/-- Fully split scalar CSR row 139106, above 388051. -/
theorem row_139106 : ordinaryPi (FullData.A.row (139106 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388051) := ⟨Elkies28.K28Q038.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139106 : Fin 149155) 388051
    Elkies28.K28Q038.datum221.translatedRoot Elkies28.K28Q038.datum222.translatedRoot Elkies28.K28Q038.datum223.translatedRoot
    Elkies28.K28Q038.datum221.exponent Elkies28.K28Q038.datum222.exponent Elkies28.K28Q038.datum223.exponent
    Elkies28.K28Q038.datum221.root Elkies28.K28Q038.datum222.root Elkies28.K28Q038.datum223.root
    32838 32839 32840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum221 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum221 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum221 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum222 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum222 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum223 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum223 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139106) =
      [(32838, 2), (32839, 2), (32840, 2)])

/-- Fully split scalar CSR row 139107, above 388081. -/
theorem row_139107 : ordinaryPi (FullData.A.row (139107 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388081) := ⟨Elkies28.K28Q038.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139107 : Fin 149155) 388081
    Elkies28.K28Q038.datum226.translatedRoot Elkies28.K28Q038.datum227.translatedRoot Elkies28.K28Q038.datum228.translatedRoot
    Elkies28.K28Q038.datum226.exponent Elkies28.K28Q038.datum227.exponent Elkies28.K28Q038.datum228.exponent
    Elkies28.K28Q038.datum226.root Elkies28.K28Q038.datum227.root Elkies28.K28Q038.datum228.root
    32843 32844 32845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum226 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum226 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum227 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum227 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum228 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum228 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139107) =
      [(32843, 2), (32844, 2), (32845, 2)])

/-- Fully split scalar CSR row 139108, above 388211. -/
theorem row_139108 : ordinaryPi (FullData.A.row (139108 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388211) := ⟨Elkies28.K28Q038.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139108 : Fin 149155) 388211
    Elkies28.K28Q038.datum235.translatedRoot Elkies28.K28Q038.datum236.translatedRoot Elkies28.K28Q038.datum237.translatedRoot
    Elkies28.K28Q038.datum235.exponent Elkies28.K28Q038.datum236.exponent Elkies28.K28Q038.datum237.exponent
    Elkies28.K28Q038.datum235.root Elkies28.K28Q038.datum236.root Elkies28.K28Q038.datum237.root
    32852 32853 32854
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum235 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum235 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32852, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum236 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum236 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum237 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum237 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32854, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139108) =
      [(32852, 2), (32853, 2), (32854, 2)])

/-- Fully split scalar CSR row 139109, above 388351. -/
theorem row_139109 : ordinaryPi (FullData.A.row (139109 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388351) := ⟨Elkies28.K28Q038.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139109 : Fin 149155) 388351
    Elkies28.K28Q038.datum243.translatedRoot Elkies28.K28Q038.datum244.translatedRoot Elkies28.K28Q038.datum245.translatedRoot
    Elkies28.K28Q038.datum243.exponent Elkies28.K28Q038.datum244.exponent Elkies28.K28Q038.datum245.exponent
    Elkies28.K28Q038.datum243.root Elkies28.K28Q038.datum244.root Elkies28.K28Q038.datum245.root
    32860 32861 32862
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum243 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum243 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum244 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum244 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum245 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum245 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32862, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139109) =
      [(32860, 2), (32861, 2), (32862, 2)])

/-- Fully split scalar CSR row 139110, above 388363. -/
theorem row_139110 : ordinaryPi (FullData.A.row (139110 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388363) := ⟨Elkies28.K28Q038.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139110 : Fin 149155) 388363
    Elkies28.K28Q038.datum246.translatedRoot Elkies28.K28Q038.datum247.translatedRoot Elkies28.K28Q038.datum248.translatedRoot
    Elkies28.K28Q038.datum246.exponent Elkies28.K28Q038.datum247.exponent Elkies28.K28Q038.datum248.exponent
    Elkies28.K28Q038.datum246.root Elkies28.K28Q038.datum247.root Elkies28.K28Q038.datum248.root
    32863 32864 32865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum246 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum246 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum247 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum247 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum248 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum248 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum248 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139110) =
      [(32863, 2), (32864, 2), (32865, 2)])

/-- Fully split scalar CSR row 139111, above 388529. -/
theorem row_139111 : ordinaryPi (FullData.A.row (139111 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388529) := ⟨Elkies28.K28Q038.datum256.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139111 : Fin 149155) 388529
    Elkies28.K28Q038.datum256.translatedRoot Elkies28.K28Q038.datum257.translatedRoot Elkies28.K28Q038.datum258.translatedRoot
    Elkies28.K28Q038.datum256.exponent Elkies28.K28Q038.datum257.exponent Elkies28.K28Q038.datum258.exponent
    Elkies28.K28Q038.datum256.root Elkies28.K28Q038.datum257.root Elkies28.K28Q038.datum258.root
    32873 32874 32875
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum256 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum256 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32873, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum257 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum257 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32874, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum258 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum258 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum258 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32875, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139111) =
      [(32873, 2), (32874, 2), (32875, 2)])

/-- Fully split scalar CSR row 139112, above 388657. -/
theorem row_139112 : ordinaryPi (FullData.A.row (139112 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388657) := ⟨Elkies28.K28Q038.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139112 : Fin 149155) 388657
    Elkies28.K28Q038.datum263.translatedRoot Elkies28.K28Q038.datum264.translatedRoot Elkies28.K28Q038.datum265.translatedRoot
    Elkies28.K28Q038.datum263.exponent Elkies28.K28Q038.datum264.exponent Elkies28.K28Q038.datum265.exponent
    Elkies28.K28Q038.datum263.root Elkies28.K28Q038.datum264.root Elkies28.K28Q038.datum265.root
    32880 32881 32882
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum263 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum263 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum263 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32880, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum264 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum264 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32881, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum265 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum265 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32882, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139112) =
      [(32880, 2), (32881, 2), (32882, 2)])

/-- Fully split scalar CSR row 139113, above 388757. -/
theorem row_139113 : ordinaryPi (FullData.A.row (139113 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388757) := ⟨Elkies28.K28Q038.datum271.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139113 : Fin 149155) 388757
    Elkies28.K28Q038.datum271.translatedRoot Elkies28.K28Q038.datum272.translatedRoot Elkies28.K28Q038.datum273.translatedRoot
    Elkies28.K28Q038.datum271.exponent Elkies28.K28Q038.datum272.exponent Elkies28.K28Q038.datum273.exponent
    Elkies28.K28Q038.datum271.root Elkies28.K28Q038.datum272.root Elkies28.K28Q038.datum273.root
    32888 32889 32890
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum271 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum271 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum271 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32888, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum272 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum272 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum273 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum273 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32890, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139113) =
      [(32888, 2), (32889, 2), (32890, 2)])

/-- Fully split scalar CSR row 139114, above 388789. -/
theorem row_139114 : ordinaryPi (FullData.A.row (139114 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388789) := ⟨Elkies28.K28Q038.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139114 : Fin 149155) 388789
    Elkies28.K28Q038.datum275.translatedRoot Elkies28.K28Q038.datum276.translatedRoot Elkies28.K28Q038.datum277.translatedRoot
    Elkies28.K28Q038.datum275.exponent Elkies28.K28Q038.datum276.exponent Elkies28.K28Q038.datum277.exponent
    Elkies28.K28Q038.datum275.root Elkies28.K28Q038.datum276.root Elkies28.K28Q038.datum277.root
    32892 32893 32894
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum275 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum275 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32892, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum276 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum276 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum277 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum277 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32894, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139114) =
      [(32892, 2), (32893, 2), (32894, 2)])

/-- Fully split scalar CSR row 139115, above 388837. -/
theorem row_139115 : ordinaryPi (FullData.A.row (139115 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388837) := ⟨Elkies28.K28Q038.datum280.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139115 : Fin 149155) 388837
    Elkies28.K28Q038.datum280.translatedRoot Elkies28.K28Q038.datum281.translatedRoot Elkies28.K28Q038.datum282.translatedRoot
    Elkies28.K28Q038.datum280.exponent Elkies28.K28Q038.datum281.exponent Elkies28.K28Q038.datum282.exponent
    Elkies28.K28Q038.datum280.root Elkies28.K28Q038.datum281.root Elkies28.K28Q038.datum282.root
    32897 32898 32899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum280 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum280 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum281 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum281 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum282 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum282 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum282 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139115) =
      [(32897, 2), (32898, 2), (32899, 2)])

/-- Fully split scalar CSR row 139116, above 388903. -/
theorem row_139116 : ordinaryPi (FullData.A.row (139116 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 388903) := ⟨Elkies28.K28Q038.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139116 : Fin 149155) 388903
    Elkies28.K28Q038.datum287.translatedRoot Elkies28.K28Q038.datum288.translatedRoot Elkies28.K28Q038.datum289.translatedRoot
    Elkies28.K28Q038.datum287.exponent Elkies28.K28Q038.datum288.exponent Elkies28.K28Q038.datum289.exponent
    Elkies28.K28Q038.datum287.root Elkies28.K28Q038.datum288.root Elkies28.K28Q038.datum289.root
    32904 32905 32906
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum287 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum287 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum288 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum288 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum289 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum289 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum289 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32906, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139116) =
      [(32904, 2), (32905, 2), (32906, 2)])

/-- Fully split scalar CSR row 139117, above 389023. -/
theorem row_139117 : ordinaryPi (FullData.A.row (139117 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389023) := ⟨Elkies28.K28Q038.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139117 : Fin 149155) 389023
    Elkies28.K28Q038.datum294.translatedRoot Elkies28.K28Q038.datum295.translatedRoot Elkies28.K28Q038.datum296.translatedRoot
    Elkies28.K28Q038.datum294.exponent Elkies28.K28Q038.datum295.exponent Elkies28.K28Q038.datum296.exponent
    Elkies28.K28Q038.datum294.root Elkies28.K28Q038.datum295.root Elkies28.K28Q038.datum296.root
    32911 32912 32913
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum294 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum294 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum295 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum295 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32912, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum296 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum296 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32913, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139117) =
      [(32911, 2), (32912, 2), (32913, 2)])

/-- Fully split scalar CSR row 139118, above 389227. -/
theorem row_139118 : ordinaryPi (FullData.A.row (139118 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389227) := ⟨Elkies28.K28Q038.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139118 : Fin 149155) 389227
    Elkies28.K28Q038.datum303.translatedRoot Elkies28.K28Q038.datum304.translatedRoot Elkies28.K28Q038.datum305.translatedRoot
    Elkies28.K28Q038.datum303.exponent Elkies28.K28Q038.datum304.exponent Elkies28.K28Q038.datum305.exponent
    Elkies28.K28Q038.datum303.root Elkies28.K28Q038.datum304.root Elkies28.K28Q038.datum305.root
    32920 32921 32922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum303 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum303 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum304 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum304 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum305 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum305 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139118) =
      [(32920, 2), (32921, 2), (32922, 2)])

/-- Fully split scalar CSR row 139119, above 389269. -/
theorem row_139119 : ordinaryPi (FullData.A.row (139119 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389269) := ⟨Elkies28.K28Q038.datum306.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139119 : Fin 149155) 389269
    Elkies28.K28Q038.datum306.translatedRoot Elkies28.K28Q038.datum307.translatedRoot Elkies28.K28Q038.datum308.translatedRoot
    Elkies28.K28Q038.datum306.exponent Elkies28.K28Q038.datum307.exponent Elkies28.K28Q038.datum308.exponent
    Elkies28.K28Q038.datum306.root Elkies28.K28Q038.datum307.root Elkies28.K28Q038.datum308.root
    32923 32924 32925
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum306 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum306 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32923, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum307 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum307 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum308 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum308 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32925, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139119) =
      [(32923, 2), (32924, 2), (32925, 2)])

/-- Fully split scalar CSR row 139120, above 389401. -/
theorem row_139120 : ordinaryPi (FullData.A.row (139120 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389401) := ⟨Elkies28.K28Q038.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139120 : Fin 149155) 389401
    Elkies28.K28Q038.datum314.translatedRoot Elkies28.K28Q038.datum315.translatedRoot Elkies28.K28Q038.datum316.translatedRoot
    Elkies28.K28Q038.datum314.exponent Elkies28.K28Q038.datum315.exponent Elkies28.K28Q038.datum316.exponent
    Elkies28.K28Q038.datum314.root Elkies28.K28Q038.datum315.root Elkies28.K28Q038.datum316.root
    32931 32932 32933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum314 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum314 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum315 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum315 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum316 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum316 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139120) =
      [(32931, 2), (32932, 2), (32933, 2)])

/-- Fully split scalar CSR row 139121, above 389461. -/
theorem row_139121 : ordinaryPi (FullData.A.row (139121 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389461) := ⟨Elkies28.K28Q038.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139121 : Fin 149155) 389461
    Elkies28.K28Q038.datum317.translatedRoot Elkies28.K28Q038.datum318.translatedRoot Elkies28.K28Q038.datum319.translatedRoot
    Elkies28.K28Q038.datum317.exponent Elkies28.K28Q038.datum318.exponent Elkies28.K28Q038.datum319.exponent
    Elkies28.K28Q038.datum317.root Elkies28.K28Q038.datum318.root Elkies28.K28Q038.datum319.root
    32934 32935 32936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum317 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum317 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum318 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum318 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum319 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum319 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139121) =
      [(32934, 2), (32935, 2), (32936, 2)])

/-- Fully split scalar CSR row 139122, above 389539. -/
theorem row_139122 : ordinaryPi (FullData.A.row (139122 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389539) := ⟨Elkies28.K28Q038.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139122 : Fin 149155) 389539
    Elkies28.K28Q038.datum324.translatedRoot Elkies28.K28Q038.datum325.translatedRoot Elkies28.K28Q038.datum326.translatedRoot
    Elkies28.K28Q038.datum324.exponent Elkies28.K28Q038.datum325.exponent Elkies28.K28Q038.datum326.exponent
    Elkies28.K28Q038.datum324.root Elkies28.K28Q038.datum325.root Elkies28.K28Q038.datum326.root
    32941 32942 32943
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum324 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum324 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32941, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum325 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum325 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32942, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum326 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum326 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32943, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139122) =
      [(32941, 2), (32942, 2), (32943, 2)])

/-- Fully split scalar CSR row 139123, above 389567. -/
theorem row_139123 : ordinaryPi (FullData.A.row (139123 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389567) := ⟨Elkies28.K28Q038.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139123 : Fin 149155) 389567
    Elkies28.K28Q038.datum328.translatedRoot Elkies28.K28Q038.datum329.translatedRoot Elkies28.K28Q038.datum330.translatedRoot
    Elkies28.K28Q038.datum328.exponent Elkies28.K28Q038.datum329.exponent Elkies28.K28Q038.datum330.exponent
    Elkies28.K28Q038.datum328.root Elkies28.K28Q038.datum329.root Elkies28.K28Q038.datum330.root
    32945 32946 32947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum328 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum328 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum329 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum329 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum330 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum330 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139123) =
      [(32945, 2), (32946, 2), (32947, 2)])

/-- Fully split scalar CSR row 139124, above 389569. -/
theorem row_139124 : ordinaryPi (FullData.A.row (139124 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389569) := ⟨Elkies28.K28Q038.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139124 : Fin 149155) 389569
    Elkies28.K28Q038.datum331.translatedRoot Elkies28.K28Q038.datum332.translatedRoot Elkies28.K28Q038.datum333.translatedRoot
    Elkies28.K28Q038.datum331.exponent Elkies28.K28Q038.datum332.exponent Elkies28.K28Q038.datum333.exponent
    Elkies28.K28Q038.datum331.root Elkies28.K28Q038.datum332.root Elkies28.K28Q038.datum333.root
    32948 32949 32950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum332 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum332 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum333 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum333 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139124) =
      [(32948, 2), (32949, 2), (32950, 2)])

/-- Fully split scalar CSR row 139125, above 389743. -/
theorem row_139125 : ordinaryPi (FullData.A.row (139125 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389743) := ⟨Elkies28.K28Q038.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139125 : Fin 149155) 389743
    Elkies28.K28Q038.datum339.translatedRoot Elkies28.K28Q038.datum340.translatedRoot Elkies28.K28Q038.datum341.translatedRoot
    Elkies28.K28Q038.datum339.exponent Elkies28.K28Q038.datum340.exponent Elkies28.K28Q038.datum341.exponent
    Elkies28.K28Q038.datum339.root Elkies28.K28Q038.datum340.root Elkies28.K28Q038.datum341.root
    32956 32957 32958
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum339 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum339 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum340 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum340 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum341 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum341 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32958, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139125) =
      [(32956, 2), (32957, 2), (32958, 2)])

/-- Fully split scalar CSR row 139126, above 389783. -/
theorem row_139126 : ordinaryPi (FullData.A.row (139126 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389783) := ⟨Elkies28.K28Q038.datum343.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139126 : Fin 149155) 389783
    Elkies28.K28Q038.datum343.translatedRoot Elkies28.K28Q038.datum344.translatedRoot Elkies28.K28Q038.datum345.translatedRoot
    Elkies28.K28Q038.datum343.exponent Elkies28.K28Q038.datum344.exponent Elkies28.K28Q038.datum345.exponent
    Elkies28.K28Q038.datum343.root Elkies28.K28Q038.datum344.root Elkies28.K28Q038.datum345.root
    32960 32961 32962
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum343 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum343 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum344 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum344 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum345 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum345 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32962, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139126) =
      [(32960, 2), (32961, 2), (32962, 2)])

/-- Fully split scalar CSR row 139127, above 389797. -/
theorem row_139127 : ordinaryPi (FullData.A.row (139127 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389797) := ⟨Elkies28.K28Q038.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139127 : Fin 149155) 389797
    Elkies28.K28Q038.datum346.translatedRoot Elkies28.K28Q038.datum347.translatedRoot Elkies28.K28Q038.datum348.translatedRoot
    Elkies28.K28Q038.datum346.exponent Elkies28.K28Q038.datum347.exponent Elkies28.K28Q038.datum348.exponent
    Elkies28.K28Q038.datum346.root Elkies28.K28Q038.datum347.root Elkies28.K28Q038.datum348.root
    32963 32964 32965
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum346 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum346 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32963, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum347 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum347 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32964, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum348 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum348 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32965, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139127) =
      [(32963, 2), (32964, 2), (32965, 2)])

/-- Fully split scalar CSR row 139128, above 389819. -/
theorem row_139128 : ordinaryPi (FullData.A.row (139128 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389819) := ⟨Elkies28.K28Q038.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139128 : Fin 149155) 389819
    Elkies28.K28Q038.datum349.translatedRoot Elkies28.K28Q038.datum350.translatedRoot Elkies28.K28Q038.datum351.translatedRoot
    Elkies28.K28Q038.datum349.exponent Elkies28.K28Q038.datum350.exponent Elkies28.K28Q038.datum351.exponent
    Elkies28.K28Q038.datum349.root Elkies28.K28Q038.datum350.root Elkies28.K28Q038.datum351.root
    32966 32967 32968
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum349 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum349 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum350 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum350 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32967, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum351 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum351 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32968, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139128) =
      [(32966, 2), (32967, 2), (32968, 2)])

/-- Fully split scalar CSR row 139129, above 389957. -/
theorem row_139129 : ordinaryPi (FullData.A.row (139129 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 389957) := ⟨Elkies28.K28Q038.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139129 : Fin 149155) 389957
    Elkies28.K28Q038.datum359.translatedRoot Elkies28.K28Q038.datum360.translatedRoot Elkies28.K28Q038.datum361.translatedRoot
    Elkies28.K28Q038.datum359.exponent Elkies28.K28Q038.datum360.exponent Elkies28.K28Q038.datum361.exponent
    Elkies28.K28Q038.datum359.root Elkies28.K28Q038.datum360.root Elkies28.K28Q038.datum361.root
    32976 32977 32978
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum359 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum359 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum360 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum360 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum361 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum361 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32978, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139129) =
      [(32976, 2), (32977, 2), (32978, 2)])

/-- Fully split scalar CSR row 139130, above 390193. -/
theorem row_139130 : ordinaryPi (FullData.A.row (139130 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390193) := ⟨Elkies28.K28Q038.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139130 : Fin 149155) 390193
    Elkies28.K28Q038.datum370.translatedRoot Elkies28.K28Q038.datum371.translatedRoot Elkies28.K28Q038.datum372.translatedRoot
    Elkies28.K28Q038.datum370.exponent Elkies28.K28Q038.datum371.exponent Elkies28.K28Q038.datum372.exponent
    Elkies28.K28Q038.datum370.root Elkies28.K28Q038.datum371.root Elkies28.K28Q038.datum372.root
    32987 32988 32989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum370 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum370 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum371 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum371 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum372 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum372 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139130) =
      [(32987, 2), (32988, 2), (32989, 2)])

/-- Fully split scalar CSR row 139131, above 390199. -/
theorem row_139131 : ordinaryPi (FullData.A.row (139131 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390199) := ⟨Elkies28.K28Q038.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139131 : Fin 149155) 390199
    Elkies28.K28Q038.datum373.translatedRoot Elkies28.K28Q038.datum374.translatedRoot Elkies28.K28Q038.datum375.translatedRoot
    Elkies28.K28Q038.datum373.exponent Elkies28.K28Q038.datum374.exponent Elkies28.K28Q038.datum375.exponent
    Elkies28.K28Q038.datum373.root Elkies28.K28Q038.datum374.root Elkies28.K28Q038.datum375.root
    32990 32991 32992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum373 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum373 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum374 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum374 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum375 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum375 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139131) =
      [(32990, 2), (32991, 2), (32992, 2)])

/-- Fully split scalar CSR row 139132, above 390209. -/
theorem row_139132 : ordinaryPi (FullData.A.row (139132 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390209) := ⟨Elkies28.K28Q038.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139132 : Fin 149155) 390209
    Elkies28.K28Q038.datum376.translatedRoot Elkies28.K28Q038.datum377.translatedRoot Elkies28.K28Q038.datum378.translatedRoot
    Elkies28.K28Q038.datum376.exponent Elkies28.K28Q038.datum377.exponent Elkies28.K28Q038.datum378.exponent
    Elkies28.K28Q038.datum376.root Elkies28.K28Q038.datum377.root Elkies28.K28Q038.datum378.root
    32993 32994 32995
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum376 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum376 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum377 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum377 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32994, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum378 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum378 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32995, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139132) =
      [(32993, 2), (32994, 2), (32995, 2)])

/-- Fully split scalar CSR row 139133, above 390307. -/
theorem row_139133 : ordinaryPi (FullData.A.row (139133 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390307) := ⟨Elkies28.K28Q038.datum381.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139133 : Fin 149155) 390307
    Elkies28.K28Q038.datum381.translatedRoot Elkies28.K28Q038.datum382.translatedRoot Elkies28.K28Q038.datum383.translatedRoot
    Elkies28.K28Q038.datum381.exponent Elkies28.K28Q038.datum382.exponent Elkies28.K28Q038.datum383.exponent
    Elkies28.K28Q038.datum381.root Elkies28.K28Q038.datum382.root Elkies28.K28Q038.datum383.root
    32998 32999 33000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum381 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum381 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum381 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum382 ∈ Elkies28.K28C164.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum382 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨32999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum383 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum383 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139133) =
      [(32998, 2), (32999, 2), (33000, 2)])

/-- Fully split scalar CSR row 139134, above 390353. -/
theorem row_139134 : ordinaryPi (FullData.A.row (139134 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390353) := ⟨Elkies28.K28Q038.datum386.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139134 : Fin 149155) 390353
    Elkies28.K28Q038.datum386.translatedRoot Elkies28.K28Q038.datum387.translatedRoot Elkies28.K28Q038.datum388.translatedRoot
    Elkies28.K28Q038.datum386.exponent Elkies28.K28Q038.datum387.exponent Elkies28.K28Q038.datum388.exponent
    Elkies28.K28Q038.datum386.root Elkies28.K28Q038.datum387.root Elkies28.K28Q038.datum388.root
    33003 33004 33005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum386 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum386 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum387 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum387 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum388 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum388 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum388 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139134) =
      [(33003, 2), (33004, 2), (33005, 2)])

/-- Fully split scalar CSR row 139135, above 390359. -/
theorem row_139135 : ordinaryPi (FullData.A.row (139135 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390359) := ⟨Elkies28.K28Q038.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139135 : Fin 149155) 390359
    Elkies28.K28Q038.datum389.translatedRoot Elkies28.K28Q038.datum390.translatedRoot Elkies28.K28Q038.datum391.translatedRoot
    Elkies28.K28Q038.datum389.exponent Elkies28.K28Q038.datum390.exponent Elkies28.K28Q038.datum391.exponent
    Elkies28.K28Q038.datum389.root Elkies28.K28Q038.datum390.root Elkies28.K28Q038.datum391.root
    33006 33007 33008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum389 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum389 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum390 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum390 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum391 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum391 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139135) =
      [(33006, 2), (33007, 2), (33008, 2)])

/-- Fully split scalar CSR row 139136, above 390391. -/
theorem row_139136 : ordinaryPi (FullData.A.row (139136 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390391) := ⟨Elkies28.K28Q038.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139136 : Fin 149155) 390391
    Elkies28.K28Q038.datum394.translatedRoot Elkies28.K28Q038.datum395.translatedRoot Elkies28.K28Q038.datum396.translatedRoot
    Elkies28.K28Q038.datum394.exponent Elkies28.K28Q038.datum395.exponent Elkies28.K28Q038.datum396.exponent
    Elkies28.K28Q038.datum394.root Elkies28.K28Q038.datum395.root Elkies28.K28Q038.datum396.root
    33011 33012 33013
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum394 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum394 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum395 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum395 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33012, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum396 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum396 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33013, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139136) =
      [(33011, 2), (33012, 2), (33013, 2)])

/-- Fully split scalar CSR row 139137, above 390407. -/
theorem row_139137 : ordinaryPi (FullData.A.row (139137 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390407) := ⟨Elkies28.K28Q038.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139137 : Fin 149155) 390407
    Elkies28.K28Q038.datum397.translatedRoot Elkies28.K28Q038.datum398.translatedRoot Elkies28.K28Q038.datum399.translatedRoot
    Elkies28.K28Q038.datum397.exponent Elkies28.K28Q038.datum398.exponent Elkies28.K28Q038.datum399.exponent
    Elkies28.K28Q038.datum397.root Elkies28.K28Q038.datum398.root Elkies28.K28Q038.datum399.root
    33014 33015 33016
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum397 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum397 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum398 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum398 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33015, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum399 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum399 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33016, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139137) =
      [(33014, 2), (33015, 2), (33016, 2)])

/-- Fully split scalar CSR row 139138, above 390493. -/
theorem row_139138 : ordinaryPi (FullData.A.row (139138 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390493) := ⟨Elkies28.K28Q039.datum006.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139138 : Fin 149155) 390493
    Elkies28.K28Q039.datum006.translatedRoot Elkies28.K28Q039.datum007.translatedRoot Elkies28.K28Q039.datum008.translatedRoot
    Elkies28.K28Q039.datum006.exponent Elkies28.K28Q039.datum007.exponent Elkies28.K28Q039.datum008.exponent
    Elkies28.K28Q039.datum006.root Elkies28.K28Q039.datum007.root Elkies28.K28Q039.datum008.root
    33023 33024 33025
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum006 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum006 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum006 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum007 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum007 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum008 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum008 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33025, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139138) =
      [(33023, 2), (33024, 2), (33025, 2)])

/-- Fully split scalar CSR row 139139, above 390527. -/
theorem row_139139 : ordinaryPi (FullData.A.row (139139 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390527) := ⟨Elkies28.K28Q039.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139139 : Fin 149155) 390527
    Elkies28.K28Q039.datum010.translatedRoot Elkies28.K28Q039.datum011.translatedRoot Elkies28.K28Q039.datum012.translatedRoot
    Elkies28.K28Q039.datum010.exponent Elkies28.K28Q039.datum011.exponent Elkies28.K28Q039.datum012.exponent
    Elkies28.K28Q039.datum010.root Elkies28.K28Q039.datum011.root Elkies28.K28Q039.datum012.root
    33027 33028 33029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum010 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum010 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum011 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum011 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum012 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum012 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139139) =
      [(33027, 2), (33028, 2), (33029, 2)])

/-- Fully split scalar CSR row 139140, above 390647. -/
theorem row_139140 : ordinaryPi (FullData.A.row (139140 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390647) := ⟨Elkies28.K28Q039.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139140 : Fin 149155) 390647
    Elkies28.K28Q039.datum015.translatedRoot Elkies28.K28Q039.datum016.translatedRoot Elkies28.K28Q039.datum017.translatedRoot
    Elkies28.K28Q039.datum015.exponent Elkies28.K28Q039.datum016.exponent Elkies28.K28Q039.datum017.exponent
    Elkies28.K28Q039.datum015.root Elkies28.K28Q039.datum016.root Elkies28.K28Q039.datum017.root
    33032 33033 33034
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum015 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum015 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum015 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum016 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum016 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum017 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum017 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33034, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139140) =
      [(33032, 2), (33033, 2), (33034, 2)])

/-- Fully split scalar CSR row 139141, above 390673. -/
theorem row_139141 : ordinaryPi (FullData.A.row (139141 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390673) := ⟨Elkies28.K28Q039.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139141 : Fin 149155) 390673
    Elkies28.K28Q039.datum019.translatedRoot Elkies28.K28Q039.datum020.translatedRoot Elkies28.K28Q039.datum021.translatedRoot
    Elkies28.K28Q039.datum019.exponent Elkies28.K28Q039.datum020.exponent Elkies28.K28Q039.datum021.exponent
    Elkies28.K28Q039.datum019.root Elkies28.K28Q039.datum020.root Elkies28.K28Q039.datum021.root
    33036 33037 33038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum019 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum019 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum019 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum020 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum020 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum020 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum021 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum021 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139141) =
      [(33036, 2), (33037, 2), (33038, 2)])

/-- Fully split scalar CSR row 139142, above 390763. -/
theorem row_139142 : ordinaryPi (FullData.A.row (139142 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390763) := ⟨Elkies28.K28Q039.datum028.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139142 : Fin 149155) 390763
    Elkies28.K28Q039.datum028.translatedRoot Elkies28.K28Q039.datum029.translatedRoot Elkies28.K28Q039.datum030.translatedRoot
    Elkies28.K28Q039.datum028.exponent Elkies28.K28Q039.datum029.exponent Elkies28.K28Q039.datum030.exponent
    Elkies28.K28Q039.datum028.root Elkies28.K28Q039.datum029.root Elkies28.K28Q039.datum030.root
    33045 33046 33047
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum028 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum028 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum028 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum029 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum029 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum029 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33046, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum030 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum030 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum030 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33047, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139142) =
      [(33045, 2), (33046, 2), (33047, 2)])

/-- Fully split scalar CSR row 139143, above 390781. -/
theorem row_139143 : ordinaryPi (FullData.A.row (139143 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390781) := ⟨Elkies28.K28Q039.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139143 : Fin 149155) 390781
    Elkies28.K28Q039.datum031.translatedRoot Elkies28.K28Q039.datum032.translatedRoot Elkies28.K28Q039.datum033.translatedRoot
    Elkies28.K28Q039.datum031.exponent Elkies28.K28Q039.datum032.exponent Elkies28.K28Q039.datum033.exponent
    Elkies28.K28Q039.datum031.root Elkies28.K28Q039.datum032.root Elkies28.K28Q039.datum033.root
    33048 33049 33050
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum031 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum031 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum031 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum032 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum032 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33049, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum033 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum033 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum033 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33050, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139143) =
      [(33048, 2), (33049, 2), (33050, 2)])

/-- Fully split scalar CSR row 139144, above 390821. -/
theorem row_139144 : ordinaryPi (FullData.A.row (139144 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390821) := ⟨Elkies28.K28Q039.datum035.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139144 : Fin 149155) 390821
    Elkies28.K28Q039.datum035.translatedRoot Elkies28.K28Q039.datum036.translatedRoot Elkies28.K28Q039.datum037.translatedRoot
    Elkies28.K28Q039.datum035.exponent Elkies28.K28Q039.datum036.exponent Elkies28.K28Q039.datum037.exponent
    Elkies28.K28Q039.datum035.root Elkies28.K28Q039.datum036.root Elkies28.K28Q039.datum037.root
    33052 33053 33054
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum035 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum035 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33052, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum036 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum036 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum037 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum037 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33054, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139144) =
      [(33052, 2), (33053, 2), (33054, 2)])

/-- Fully split scalar CSR row 139145, above 390851. -/
theorem row_139145 : ordinaryPi (FullData.A.row (139145 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 390851) := ⟨Elkies28.K28Q039.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139145 : Fin 149155) 390851
    Elkies28.K28Q039.datum038.translatedRoot Elkies28.K28Q039.datum039.translatedRoot Elkies28.K28Q039.datum040.translatedRoot
    Elkies28.K28Q039.datum038.exponent Elkies28.K28Q039.datum039.exponent Elkies28.K28Q039.datum040.exponent
    Elkies28.K28Q039.datum038.root Elkies28.K28Q039.datum039.root Elkies28.K28Q039.datum040.root
    33055 33056 33057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum038 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum038 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum039 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum039 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum040 ∈ Elkies28.K28C165.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum040 ∈ Elkies28.K28T00N020.rawData := by
        rw [Elkies28.K28T00N020.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q039.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨33057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139145) =
      [(33055, 2), (33056, 2), (33057, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
