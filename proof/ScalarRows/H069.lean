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
/-- Fully split scalar CSR row 140546, above 497597. -/
theorem row_140546 : ordinaryPi (FullData.A.row (140546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497597) := ⟨Elkies28.K28Q059.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140546 : Fin 149155) 497597
    Elkies28.K28Q059.datum236.translatedRoot Elkies28.K28Q059.datum237.translatedRoot Elkies28.K28Q059.datum238.translatedRoot
    Elkies28.K28Q059.datum236.exponent Elkies28.K28Q059.datum237.exponent Elkies28.K28Q059.datum238.exponent
    Elkies28.K28Q059.datum236.root Elkies28.K28Q059.datum237.root Elkies28.K28Q059.datum238.root
    41253 41254 41255
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum236 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum236 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum237 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum237 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum238 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum238 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41255, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140546) =
      [(41253, 2), (41254, 2), (41255, 2)])

/-- Fully split scalar CSR row 140547, above 497603. -/
theorem row_140547 : ordinaryPi (FullData.A.row (140547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497603) := ⟨Elkies28.K28Q059.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140547 : Fin 149155) 497603
    Elkies28.K28Q059.datum239.translatedRoot Elkies28.K28Q059.datum240.translatedRoot Elkies28.K28Q059.datum241.translatedRoot
    Elkies28.K28Q059.datum239.exponent Elkies28.K28Q059.datum240.exponent Elkies28.K28Q059.datum241.exponent
    Elkies28.K28Q059.datum239.root Elkies28.K28Q059.datum240.root Elkies28.K28Q059.datum241.root
    41256 41257 41258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum239 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum239 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum240 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum240 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum241 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum241 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140547) =
      [(41256, 2), (41257, 2), (41258, 2)])

/-- Fully split scalar CSR row 140548, above 497659. -/
theorem row_140548 : ordinaryPi (FullData.A.row (140548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497659) := ⟨Elkies28.K28Q059.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140548 : Fin 149155) 497659
    Elkies28.K28Q059.datum242.translatedRoot Elkies28.K28Q059.datum243.translatedRoot Elkies28.K28Q059.datum244.translatedRoot
    Elkies28.K28Q059.datum242.exponent Elkies28.K28Q059.datum243.exponent Elkies28.K28Q059.datum244.exponent
    Elkies28.K28Q059.datum242.root Elkies28.K28Q059.datum243.root Elkies28.K28Q059.datum244.root
    41259 41260 41261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum242 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum242 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum243 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum243 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum244 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum244 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140548) =
      [(41259, 2), (41260, 2), (41261, 2)])

/-- Fully split scalar CSR row 140549, above 497671. -/
theorem row_140549 : ordinaryPi (FullData.A.row (140549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497671) := ⟨Elkies28.K28Q059.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140549 : Fin 149155) 497671
    Elkies28.K28Q059.datum246.translatedRoot Elkies28.K28Q059.datum247.translatedRoot Elkies28.K28Q059.datum248.translatedRoot
    Elkies28.K28Q059.datum246.exponent Elkies28.K28Q059.datum247.exponent Elkies28.K28Q059.datum248.exponent
    Elkies28.K28Q059.datum246.root Elkies28.K28Q059.datum247.root Elkies28.K28Q059.datum248.root
    41263 41264 41265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum246 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum246 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum246 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum247 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum247 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum248 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum248 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140549) =
      [(41263, 2), (41264, 2), (41265, 2)])

/-- Fully split scalar CSR row 140550, above 497737. -/
theorem row_140550 : ordinaryPi (FullData.A.row (140550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497737) := ⟨Elkies28.K28Q059.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140550 : Fin 149155) 497737
    Elkies28.K28Q059.datum255.translatedRoot Elkies28.K28Q059.datum256.translatedRoot Elkies28.K28Q059.datum257.translatedRoot
    Elkies28.K28Q059.datum255.exponent Elkies28.K28Q059.datum256.exponent Elkies28.K28Q059.datum257.exponent
    Elkies28.K28Q059.datum255.root Elkies28.K28Q059.datum256.root Elkies28.K28Q059.datum257.root
    41272 41273 41274
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum255 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum255 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41272, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum256 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum256 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum257 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum257 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41274, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140550) =
      [(41272, 2), (41273, 2), (41274, 2)])

/-- Fully split scalar CSR row 140551, above 497839. -/
theorem row_140551 : ordinaryPi (FullData.A.row (140551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497839) := ⟨Elkies28.K28Q059.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140551 : Fin 149155) 497839
    Elkies28.K28Q059.datum260.translatedRoot Elkies28.K28Q059.datum261.translatedRoot Elkies28.K28Q059.datum262.translatedRoot
    Elkies28.K28Q059.datum260.exponent Elkies28.K28Q059.datum261.exponent Elkies28.K28Q059.datum262.exponent
    Elkies28.K28Q059.datum260.root Elkies28.K28Q059.datum261.root Elkies28.K28Q059.datum262.root
    41277 41278 41279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum260 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum260 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum261 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum261 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum262 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum262 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140551) =
      [(41277, 2), (41278, 2), (41279, 2)])

/-- Fully split scalar CSR row 140552, above 497899. -/
theorem row_140552 : ordinaryPi (FullData.A.row (140552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497899) := ⟨Elkies28.K28Q059.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140552 : Fin 149155) 497899
    Elkies28.K28Q059.datum266.translatedRoot Elkies28.K28Q059.datum267.translatedRoot Elkies28.K28Q059.datum268.translatedRoot
    Elkies28.K28Q059.datum266.exponent Elkies28.K28Q059.datum267.exponent Elkies28.K28Q059.datum268.exponent
    Elkies28.K28Q059.datum266.root Elkies28.K28Q059.datum267.root Elkies28.K28Q059.datum268.root
    41283 41284 41285
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum266 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum266 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41283, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum267 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum267 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum267 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum268 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum268 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41285, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140552) =
      [(41283, 2), (41284, 2), (41285, 2)])

/-- Fully split scalar CSR row 140553, above 497993. -/
theorem row_140553 : ordinaryPi (FullData.A.row (140553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497993) := ⟨Elkies28.K28Q059.datum274.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140553 : Fin 149155) 497993
    Elkies28.K28Q059.datum274.translatedRoot Elkies28.K28Q059.datum275.translatedRoot Elkies28.K28Q059.datum276.translatedRoot
    Elkies28.K28Q059.datum274.exponent Elkies28.K28Q059.datum275.exponent Elkies28.K28Q059.datum276.exponent
    Elkies28.K28Q059.datum274.root Elkies28.K28Q059.datum275.root Elkies28.K28Q059.datum276.root
    41291 41292 41293
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum274 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum274 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41291, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum275 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum275 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum276 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum276 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41293, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140553) =
      [(41291, 2), (41292, 2), (41293, 2)])

/-- Fully split scalar CSR row 140554, above 498163. -/
theorem row_140554 : ordinaryPi (FullData.A.row (140554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498163) := ⟨Elkies28.K28Q059.datum281.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140554 : Fin 149155) 498163
    Elkies28.K28Q059.datum281.translatedRoot Elkies28.K28Q059.datum282.translatedRoot Elkies28.K28Q059.datum283.translatedRoot
    Elkies28.K28Q059.datum281.exponent Elkies28.K28Q059.datum282.exponent Elkies28.K28Q059.datum283.exponent
    Elkies28.K28Q059.datum281.root Elkies28.K28Q059.datum282.root Elkies28.K28Q059.datum283.root
    41298 41299 41300
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum281 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum281 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum281 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41298, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum282 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum282 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum283 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum283 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41300, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140554) =
      [(41298, 2), (41299, 2), (41300, 2)])

/-- Fully split scalar CSR row 140555, above 498271. -/
theorem row_140555 : ordinaryPi (FullData.A.row (140555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498271) := ⟨Elkies28.K28Q059.datum287.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140555 : Fin 149155) 498271
    Elkies28.K28Q059.datum287.translatedRoot Elkies28.K28Q059.datum288.translatedRoot Elkies28.K28Q059.datum289.translatedRoot
    Elkies28.K28Q059.datum287.exponent Elkies28.K28Q059.datum288.exponent Elkies28.K28Q059.datum289.exponent
    Elkies28.K28Q059.datum287.root Elkies28.K28Q059.datum288.root Elkies28.K28Q059.datum289.root
    41304 41305 41306
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum287 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum287 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum287 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum288 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum288 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41305, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum289 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum289 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41306, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140555) =
      [(41304, 2), (41305, 2), (41306, 2)])

/-- Fully split scalar CSR row 140556, above 498343. -/
theorem row_140556 : ordinaryPi (FullData.A.row (140556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498343) := ⟨Elkies28.K28Q059.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140556 : Fin 149155) 498343
    Elkies28.K28Q059.datum291.translatedRoot Elkies28.K28Q059.datum292.translatedRoot Elkies28.K28Q059.datum293.translatedRoot
    Elkies28.K28Q059.datum291.exponent Elkies28.K28Q059.datum292.exponent Elkies28.K28Q059.datum293.exponent
    Elkies28.K28Q059.datum291.root Elkies28.K28Q059.datum292.root Elkies28.K28Q059.datum293.root
    41308 41309 41310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum291 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum291 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum291 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum292 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum292 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum293 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum293 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140556) =
      [(41308, 2), (41309, 2), (41310, 2)])

/-- Fully split scalar CSR row 140557, above 498391. -/
theorem row_140557 : ordinaryPi (FullData.A.row (140557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498391) := ⟨Elkies28.K28Q059.datum295.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140557 : Fin 149155) 498391
    Elkies28.K28Q059.datum295.translatedRoot Elkies28.K28Q059.datum296.translatedRoot Elkies28.K28Q059.datum297.translatedRoot
    Elkies28.K28Q059.datum295.exponent Elkies28.K28Q059.datum296.exponent Elkies28.K28Q059.datum297.exponent
    Elkies28.K28Q059.datum295.root Elkies28.K28Q059.datum296.root Elkies28.K28Q059.datum297.root
    41312 41313 41314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum295 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum295 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum296 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum296 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum296 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum297 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum297 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140557) =
      [(41312, 2), (41313, 2), (41314, 2)])

/-- Fully split scalar CSR row 140558, above 498467. -/
theorem row_140558 : ordinaryPi (FullData.A.row (140558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498467) := ⟨Elkies28.K28Q059.datum300.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140558 : Fin 149155) 498467
    Elkies28.K28Q059.datum300.translatedRoot Elkies28.K28Q059.datum301.translatedRoot Elkies28.K28Q059.datum302.translatedRoot
    Elkies28.K28Q059.datum300.exponent Elkies28.K28Q059.datum301.exponent Elkies28.K28Q059.datum302.exponent
    Elkies28.K28Q059.datum300.root Elkies28.K28Q059.datum301.root Elkies28.K28Q059.datum302.root
    41317 41318 41319
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum300 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum300 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum300 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41317, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum301 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum301 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum302 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum302 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum302 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41319, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140558) =
      [(41317, 2), (41318, 2), (41319, 2)])

/-- Fully split scalar CSR row 140559, above 498469. -/
theorem row_140559 : ordinaryPi (FullData.A.row (140559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498469) := ⟨Elkies28.K28Q059.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140559 : Fin 149155) 498469
    Elkies28.K28Q059.datum303.translatedRoot Elkies28.K28Q059.datum304.translatedRoot Elkies28.K28Q059.datum305.translatedRoot
    Elkies28.K28Q059.datum303.exponent Elkies28.K28Q059.datum304.exponent Elkies28.K28Q059.datum305.exponent
    Elkies28.K28Q059.datum303.root Elkies28.K28Q059.datum304.root Elkies28.K28Q059.datum305.root
    41320 41321 41322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum303 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum303 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum304 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum304 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum305 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum305 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140559) =
      [(41320, 2), (41321, 2), (41322, 2)])

/-- Fully split scalar CSR row 140560, above 498653. -/
theorem row_140560 : ordinaryPi (FullData.A.row (140560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498653) := ⟨Elkies28.K28Q059.datum312.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140560 : Fin 149155) 498653
    Elkies28.K28Q059.datum312.translatedRoot Elkies28.K28Q059.datum313.translatedRoot Elkies28.K28Q059.datum314.translatedRoot
    Elkies28.K28Q059.datum312.exponent Elkies28.K28Q059.datum313.exponent Elkies28.K28Q059.datum314.exponent
    Elkies28.K28Q059.datum312.root Elkies28.K28Q059.datum313.root Elkies28.K28Q059.datum314.root
    41329 41330 41331
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum312 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum312 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum312 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41329, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum313 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum313 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum313 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum314 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum314 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum314 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41331, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140560) =
      [(41329, 2), (41330, 2), (41331, 2)])

/-- Fully split scalar CSR row 140561, above 498679. -/
theorem row_140561 : ordinaryPi (FullData.A.row (140561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498679) := ⟨Elkies28.K28Q059.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140561 : Fin 149155) 498679
    Elkies28.K28Q059.datum315.translatedRoot Elkies28.K28Q059.datum316.translatedRoot Elkies28.K28Q059.datum317.translatedRoot
    Elkies28.K28Q059.datum315.exponent Elkies28.K28Q059.datum316.exponent Elkies28.K28Q059.datum317.exponent
    Elkies28.K28Q059.datum315.root Elkies28.K28Q059.datum316.root Elkies28.K28Q059.datum317.root
    41332 41333 41334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum315 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum315 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum315 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum316 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum316 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum317 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum317 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140561) =
      [(41332, 2), (41333, 2), (41334, 2)])

/-- Fully split scalar CSR row 140562, above 498749. -/
theorem row_140562 : ordinaryPi (FullData.A.row (140562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498749) := ⟨Elkies28.K28Q059.datum318.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140562 : Fin 149155) 498749
    Elkies28.K28Q059.datum318.translatedRoot Elkies28.K28Q059.datum319.translatedRoot Elkies28.K28Q059.datum320.translatedRoot
    Elkies28.K28Q059.datum318.exponent Elkies28.K28Q059.datum319.exponent Elkies28.K28Q059.datum320.exponent
    Elkies28.K28Q059.datum318.root Elkies28.K28Q059.datum319.root Elkies28.K28Q059.datum320.root
    41335 41336 41337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum318 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum318 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum319 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum319 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum320 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum320 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140562) =
      [(41335, 2), (41336, 2), (41337, 2)])

/-- Fully split scalar CSR row 140563, above 498833. -/
theorem row_140563 : ordinaryPi (FullData.A.row (140563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 498833) := ⟨Elkies28.K28Q059.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140563 : Fin 149155) 498833
    Elkies28.K28Q059.datum325.translatedRoot Elkies28.K28Q059.datum326.translatedRoot Elkies28.K28Q059.datum327.translatedRoot
    Elkies28.K28Q059.datum325.exponent Elkies28.K28Q059.datum326.exponent Elkies28.K28Q059.datum327.exponent
    Elkies28.K28Q059.datum325.root Elkies28.K28Q059.datum326.root Elkies28.K28Q059.datum327.root
    41342 41343 41344
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum325 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum325 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum325 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum326 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum326 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum327 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum327 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41344, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140563) =
      [(41342, 2), (41343, 2), (41344, 2)])

/-- Fully split scalar CSR row 140564, above 499129. -/
theorem row_140564 : ordinaryPi (FullData.A.row (140564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499129) := ⟨Elkies28.K28Q059.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140564 : Fin 149155) 499129
    Elkies28.K28Q059.datum341.translatedRoot Elkies28.K28Q059.datum342.translatedRoot Elkies28.K28Q059.datum343.translatedRoot
    Elkies28.K28Q059.datum341.exponent Elkies28.K28Q059.datum342.exponent Elkies28.K28Q059.datum343.exponent
    Elkies28.K28Q059.datum341.root Elkies28.K28Q059.datum342.root Elkies28.K28Q059.datum343.root
    41358 41359 41360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum341 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum341 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum342 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum342 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum343 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum343 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140564) =
      [(41358, 2), (41359, 2), (41360, 2)])

/-- Fully split scalar CSR row 140565, above 499133. -/
theorem row_140565 : ordinaryPi (FullData.A.row (140565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499133) := ⟨Elkies28.K28Q059.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140565 : Fin 149155) 499133
    Elkies28.K28Q059.datum344.translatedRoot Elkies28.K28Q059.datum345.translatedRoot Elkies28.K28Q059.datum346.translatedRoot
    Elkies28.K28Q059.datum344.exponent Elkies28.K28Q059.datum345.exponent Elkies28.K28Q059.datum346.exponent
    Elkies28.K28Q059.datum344.root Elkies28.K28Q059.datum345.root Elkies28.K28Q059.datum346.root
    41361 41362 41363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum344 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum344 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum345 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum345 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum346 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum346 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140565) =
      [(41361, 2), (41362, 2), (41363, 2)])

/-- Fully split scalar CSR row 140566, above 499139. -/
theorem row_140566 : ordinaryPi (FullData.A.row (140566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499139) := ⟨Elkies28.K28Q059.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140566 : Fin 149155) 499139
    Elkies28.K28Q059.datum347.translatedRoot Elkies28.K28Q059.datum348.translatedRoot Elkies28.K28Q059.datum349.translatedRoot
    Elkies28.K28Q059.datum347.exponent Elkies28.K28Q059.datum348.exponent Elkies28.K28Q059.datum349.exponent
    Elkies28.K28Q059.datum347.root Elkies28.K28Q059.datum348.root Elkies28.K28Q059.datum349.root
    41364 41365 41366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum347 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum347 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum347 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum348 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum348 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum348 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum349 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum349 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140566) =
      [(41364, 2), (41365, 2), (41366, 2)])

/-- Fully split scalar CSR row 140567, above 499141. -/
theorem row_140567 : ordinaryPi (FullData.A.row (140567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499141) := ⟨Elkies28.K28Q059.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140567 : Fin 149155) 499141
    Elkies28.K28Q059.datum350.translatedRoot Elkies28.K28Q059.datum351.translatedRoot Elkies28.K28Q059.datum352.translatedRoot
    Elkies28.K28Q059.datum350.exponent Elkies28.K28Q059.datum351.exponent Elkies28.K28Q059.datum352.exponent
    Elkies28.K28Q059.datum350.root Elkies28.K28Q059.datum351.root Elkies28.K28Q059.datum352.root
    41367 41368 41369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum350 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum350 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum351 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum351 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum351 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum352 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum352 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum352 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140567) =
      [(41367, 2), (41368, 2), (41369, 2)])

/-- Fully split scalar CSR row 140568, above 499151. -/
theorem row_140568 : ordinaryPi (FullData.A.row (140568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499151) := ⟨Elkies28.K28Q059.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140568 : Fin 149155) 499151
    Elkies28.K28Q059.datum353.translatedRoot Elkies28.K28Q059.datum354.translatedRoot Elkies28.K28Q059.datum355.translatedRoot
    Elkies28.K28Q059.datum353.exponent Elkies28.K28Q059.datum354.exponent Elkies28.K28Q059.datum355.exponent
    Elkies28.K28Q059.datum353.root Elkies28.K28Q059.datum354.root Elkies28.K28Q059.datum355.root
    41370 41371 41372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum353 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum353 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum353 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum354 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum354 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum355 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum355 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140568) =
      [(41370, 2), (41371, 2), (41372, 2)])

/-- Fully split scalar CSR row 140569, above 499229. -/
theorem row_140569 : ordinaryPi (FullData.A.row (140569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499229) := ⟨Elkies28.K28Q059.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140569 : Fin 149155) 499229
    Elkies28.K28Q059.datum358.translatedRoot Elkies28.K28Q059.datum359.translatedRoot Elkies28.K28Q059.datum360.translatedRoot
    Elkies28.K28Q059.datum358.exponent Elkies28.K28Q059.datum359.exponent Elkies28.K28Q059.datum360.exponent
    Elkies28.K28Q059.datum358.root Elkies28.K28Q059.datum359.root Elkies28.K28Q059.datum360.root
    41375 41376 41377
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum358 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum358 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum358 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum359 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum359 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum359 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum360 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum360 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum360 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41377, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140569) =
      [(41375, 2), (41376, 2), (41377, 2)])

/-- Fully split scalar CSR row 140570, above 499267. -/
theorem row_140570 : ordinaryPi (FullData.A.row (140570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499267) := ⟨Elkies28.K28Q059.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140570 : Fin 149155) 499267
    Elkies28.K28Q059.datum362.translatedRoot Elkies28.K28Q059.datum363.translatedRoot Elkies28.K28Q059.datum364.translatedRoot
    Elkies28.K28Q059.datum362.exponent Elkies28.K28Q059.datum363.exponent Elkies28.K28Q059.datum364.exponent
    Elkies28.K28Q059.datum362.root Elkies28.K28Q059.datum363.root Elkies28.K28Q059.datum364.root
    41379 41380 41381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum362 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum362 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum363 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum363 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum364 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum364 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum364 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140570) =
      [(41379, 2), (41380, 2), (41381, 2)])

/-- Fully split scalar CSR row 140571, above 499361. -/
theorem row_140571 : ordinaryPi (FullData.A.row (140571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499361) := ⟨Elkies28.K28Q059.datum368.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140571 : Fin 149155) 499361
    Elkies28.K28Q059.datum368.translatedRoot Elkies28.K28Q059.datum369.translatedRoot Elkies28.K28Q059.datum370.translatedRoot
    Elkies28.K28Q059.datum368.exponent Elkies28.K28Q059.datum369.exponent Elkies28.K28Q059.datum370.exponent
    Elkies28.K28Q059.datum368.root Elkies28.K28Q059.datum369.root Elkies28.K28Q059.datum370.root
    41385 41386 41387
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum368 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum368 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum369 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum369 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41386, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum370 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum370 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41387, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140571) =
      [(41385, 2), (41386, 2), (41387, 2)])

/-- Fully split scalar CSR row 140572, above 499571. -/
theorem row_140572 : ordinaryPi (FullData.A.row (140572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499571) := ⟨Elkies28.K28Q059.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140572 : Fin 149155) 499571
    Elkies28.K28Q059.datum383.translatedRoot Elkies28.K28Q059.datum384.translatedRoot Elkies28.K28Q059.datum385.translatedRoot
    Elkies28.K28Q059.datum383.exponent Elkies28.K28Q059.datum384.exponent Elkies28.K28Q059.datum385.exponent
    Elkies28.K28Q059.datum383.root Elkies28.K28Q059.datum384.root Elkies28.K28Q059.datum385.root
    41400 41401 41402
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum383 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum383 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum384 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum384 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41401, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum385 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum385 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41402, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140572) =
      [(41400, 2), (41401, 2), (41402, 2)])

/-- Fully split scalar CSR row 140573, above 499637. -/
theorem row_140573 : ordinaryPi (FullData.A.row (140573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499637) := ⟨Elkies28.K28Q059.datum390.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140573 : Fin 149155) 499637
    Elkies28.K28Q059.datum390.translatedRoot Elkies28.K28Q059.datum391.translatedRoot Elkies28.K28Q059.datum392.translatedRoot
    Elkies28.K28Q059.datum390.exponent Elkies28.K28Q059.datum391.exponent Elkies28.K28Q059.datum392.exponent
    Elkies28.K28Q059.datum390.root Elkies28.K28Q059.datum391.root Elkies28.K28Q059.datum392.root
    41407 41408 41409
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum390 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum390 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum391 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum391 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41408, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum392 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum392 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum392 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41409, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140573) =
      [(41407, 2), (41408, 2), (41409, 2)])

/-- Fully split scalar CSR row 140574, above 499879. -/
theorem row_140574 : ordinaryPi (FullData.A.row (140574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 499879) := ⟨Elkies28.K28Q060.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140574 : Fin 149155) 499879
    Elkies28.K28Q060.datum007.translatedRoot Elkies28.K28Q060.datum008.translatedRoot Elkies28.K28Q060.datum009.translatedRoot
    Elkies28.K28Q060.datum007.exponent Elkies28.K28Q060.datum008.exponent Elkies28.K28Q060.datum009.exponent
    Elkies28.K28Q060.datum007.root Elkies28.K28Q060.datum008.root Elkies28.K28Q060.datum009.root
    41424 41425 41426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum007 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum007 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum008 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum008 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum008 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum009 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum009 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140574) =
      [(41424, 2), (41425, 2), (41426, 2)])

/-- Fully split scalar CSR row 140575, above 500209. -/
theorem row_140575 : ordinaryPi (FullData.A.row (140575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500209) := ⟨Elkies28.K28Q060.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140575 : Fin 149155) 500209
    Elkies28.K28Q060.datum023.translatedRoot Elkies28.K28Q060.datum024.translatedRoot Elkies28.K28Q060.datum025.translatedRoot
    Elkies28.K28Q060.datum023.exponent Elkies28.K28Q060.datum024.exponent Elkies28.K28Q060.datum025.exponent
    Elkies28.K28Q060.datum023.root Elkies28.K28Q060.datum024.root Elkies28.K28Q060.datum025.root
    41440 41441 41442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum023 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum023 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum024 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum024 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum025 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum025 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum025 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140575) =
      [(41440, 2), (41441, 2), (41442, 2)])

/-- Fully split scalar CSR row 140576, above 500389. -/
theorem row_140576 : ordinaryPi (FullData.A.row (140576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500389) := ⟨Elkies28.K28Q060.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140576 : Fin 149155) 500389
    Elkies28.K28Q060.datum030.translatedRoot Elkies28.K28Q060.datum031.translatedRoot Elkies28.K28Q060.datum032.translatedRoot
    Elkies28.K28Q060.datum030.exponent Elkies28.K28Q060.datum031.exponent Elkies28.K28Q060.datum032.exponent
    Elkies28.K28Q060.datum030.root Elkies28.K28Q060.datum031.root Elkies28.K28Q060.datum032.root
    41447 41448 41449
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum030 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum030 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum031 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum031 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum032 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum032 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41449, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140576) =
      [(41447, 2), (41448, 2), (41449, 2)])

/-- Fully split scalar CSR row 140577, above 500393. -/
theorem row_140577 : ordinaryPi (FullData.A.row (140577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500393) := ⟨Elkies28.K28Q060.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140577 : Fin 149155) 500393
    Elkies28.K28Q060.datum033.translatedRoot Elkies28.K28Q060.datum034.translatedRoot Elkies28.K28Q060.datum035.translatedRoot
    Elkies28.K28Q060.datum033.exponent Elkies28.K28Q060.datum034.exponent Elkies28.K28Q060.datum035.exponent
    Elkies28.K28Q060.datum033.root Elkies28.K28Q060.datum034.root Elkies28.K28Q060.datum035.root
    41450 41451 41452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum033 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum033 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum033 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum034 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum034 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum034 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum035 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum035 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum035 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140577) =
      [(41450, 2), (41451, 2), (41452, 2)])

/-- Fully split scalar CSR row 140578, above 500431. -/
theorem row_140578 : ordinaryPi (FullData.A.row (140578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500431) := ⟨Elkies28.K28Q060.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140578 : Fin 149155) 500431
    Elkies28.K28Q060.datum038.translatedRoot Elkies28.K28Q060.datum039.translatedRoot Elkies28.K28Q060.datum040.translatedRoot
    Elkies28.K28Q060.datum038.exponent Elkies28.K28Q060.datum039.exponent Elkies28.K28Q060.datum040.exponent
    Elkies28.K28Q060.datum038.root Elkies28.K28Q060.datum039.root Elkies28.K28Q060.datum040.root
    41455 41456 41457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum038 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum038 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum038 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum039 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum039 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum040 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum040 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140578) =
      [(41455, 2), (41456, 2), (41457, 2)])

/-- Fully split scalar CSR row 140579, above 500443. -/
theorem row_140579 : ordinaryPi (FullData.A.row (140579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500443) := ⟨Elkies28.K28Q060.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140579 : Fin 149155) 500443
    Elkies28.K28Q060.datum041.translatedRoot Elkies28.K28Q060.datum042.translatedRoot Elkies28.K28Q060.datum043.translatedRoot
    Elkies28.K28Q060.datum041.exponent Elkies28.K28Q060.datum042.exponent Elkies28.K28Q060.datum043.exponent
    Elkies28.K28Q060.datum041.root Elkies28.K28Q060.datum042.root Elkies28.K28Q060.datum043.root
    41458 41459 41460
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum041 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum041 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41458, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum042 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum042 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum043 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum043 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41460, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140579) =
      [(41458, 2), (41459, 2), (41460, 2)])

/-- Fully split scalar CSR row 140580, above 500579. -/
theorem row_140580 : ordinaryPi (FullData.A.row (140580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500579) := ⟨Elkies28.K28Q060.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140580 : Fin 149155) 500579
    Elkies28.K28Q060.datum051.translatedRoot Elkies28.K28Q060.datum052.translatedRoot Elkies28.K28Q060.datum053.translatedRoot
    Elkies28.K28Q060.datum051.exponent Elkies28.K28Q060.datum052.exponent Elkies28.K28Q060.datum053.exponent
    Elkies28.K28Q060.datum051.root Elkies28.K28Q060.datum052.root Elkies28.K28Q060.datum053.root
    41468 41469 41470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum051 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum051 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum051 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum052 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum052 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum053 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum053 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140580) =
      [(41468, 2), (41469, 2), (41470, 2)])

/-- Fully split scalar CSR row 140581, above 500587. -/
theorem row_140581 : ordinaryPi (FullData.A.row (140581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500587) := ⟨Elkies28.K28Q060.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140581 : Fin 149155) 500587
    Elkies28.K28Q060.datum054.translatedRoot Elkies28.K28Q060.datum055.translatedRoot Elkies28.K28Q060.datum056.translatedRoot
    Elkies28.K28Q060.datum054.exponent Elkies28.K28Q060.datum055.exponent Elkies28.K28Q060.datum056.exponent
    Elkies28.K28Q060.datum054.root Elkies28.K28Q060.datum055.root Elkies28.K28Q060.datum056.root
    41471 41472 41473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum054 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum054 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum054 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum055 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum055 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum056 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum056 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140581) =
      [(41471, 2), (41472, 2), (41473, 2)])

/-- Fully split scalar CSR row 140582, above 500729. -/
theorem row_140582 : ordinaryPi (FullData.A.row (140582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500729) := ⟨Elkies28.K28Q060.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140582 : Fin 149155) 500729
    Elkies28.K28Q060.datum064.translatedRoot Elkies28.K28Q060.datum065.translatedRoot Elkies28.K28Q060.datum066.translatedRoot
    Elkies28.K28Q060.datum064.exponent Elkies28.K28Q060.datum065.exponent Elkies28.K28Q060.datum066.exponent
    Elkies28.K28Q060.datum064.root Elkies28.K28Q060.datum065.root Elkies28.K28Q060.datum066.root
    41481 41482 41483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum064 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum064 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum064 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum065 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum065 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum065 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum066 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum066 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140582) =
      [(41481, 2), (41482, 2), (41483, 2)])

/-- Fully split scalar CSR row 140583, above 500923. -/
theorem row_140583 : ordinaryPi (FullData.A.row (140583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500923) := ⟨Elkies28.K28Q060.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140583 : Fin 149155) 500923
    Elkies28.K28Q060.datum077.translatedRoot Elkies28.K28Q060.datum078.translatedRoot Elkies28.K28Q060.datum079.translatedRoot
    Elkies28.K28Q060.datum077.exponent Elkies28.K28Q060.datum078.exponent Elkies28.K28Q060.datum079.exponent
    Elkies28.K28Q060.datum077.root Elkies28.K28Q060.datum078.root Elkies28.K28Q060.datum079.root
    41494 41495 41496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum077 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum077 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum078 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum078 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum079 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum079 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum079 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140583) =
      [(41494, 2), (41495, 2), (41496, 2)])

/-- Fully split scalar CSR row 140584, above 500947. -/
theorem row_140584 : ordinaryPi (FullData.A.row (140584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500947) := ⟨Elkies28.K28Q060.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140584 : Fin 149155) 500947
    Elkies28.K28Q060.datum081.translatedRoot Elkies28.K28Q060.datum082.translatedRoot Elkies28.K28Q060.datum083.translatedRoot
    Elkies28.K28Q060.datum081.exponent Elkies28.K28Q060.datum082.exponent Elkies28.K28Q060.datum083.exponent
    Elkies28.K28Q060.datum081.root Elkies28.K28Q060.datum082.root Elkies28.K28Q060.datum083.root
    41498 41499 41500
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum081 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum081 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41498, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum082 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum082 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum083 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum083 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41500, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140584) =
      [(41498, 2), (41499, 2), (41500, 2)])

/-- Fully split scalar CSR row 140585, above 500953. -/
theorem row_140585 : ordinaryPi (FullData.A.row (140585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 500953) := ⟨Elkies28.K28Q060.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140585 : Fin 149155) 500953
    Elkies28.K28Q060.datum084.translatedRoot Elkies28.K28Q060.datum085.translatedRoot Elkies28.K28Q060.datum086.translatedRoot
    Elkies28.K28Q060.datum084.exponent Elkies28.K28Q060.datum085.exponent Elkies28.K28Q060.datum086.exponent
    Elkies28.K28Q060.datum084.root Elkies28.K28Q060.datum085.root Elkies28.K28Q060.datum086.root
    41501 41502 41503
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum084 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum084 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum085 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum085 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41502, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum086 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum086 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum086 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41503, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140585) =
      [(41501, 2), (41502, 2), (41503, 2)])

/-- Fully split scalar CSR row 140586, above 501077. -/
theorem row_140586 : ordinaryPi (FullData.A.row (140586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501077) := ⟨Elkies28.K28Q060.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140586 : Fin 149155) 501077
    Elkies28.K28Q060.datum091.translatedRoot Elkies28.K28Q060.datum092.translatedRoot Elkies28.K28Q060.datum093.translatedRoot
    Elkies28.K28Q060.datum091.exponent Elkies28.K28Q060.datum092.exponent Elkies28.K28Q060.datum093.exponent
    Elkies28.K28Q060.datum091.root Elkies28.K28Q060.datum092.root Elkies28.K28Q060.datum093.root
    41508 41509 41510
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum091 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum091 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41508, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum092 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum092 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41509, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum093 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum093 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum093 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41510, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140586) =
      [(41508, 2), (41509, 2), (41510, 2)])

/-- Fully split scalar CSR row 140587, above 501089. -/
theorem row_140587 : ordinaryPi (FullData.A.row (140587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501089) := ⟨Elkies28.K28Q060.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140587 : Fin 149155) 501089
    Elkies28.K28Q060.datum094.translatedRoot Elkies28.K28Q060.datum095.translatedRoot Elkies28.K28Q060.datum096.translatedRoot
    Elkies28.K28Q060.datum094.exponent Elkies28.K28Q060.datum095.exponent Elkies28.K28Q060.datum096.exponent
    Elkies28.K28Q060.datum094.root Elkies28.K28Q060.datum095.root Elkies28.K28Q060.datum096.root
    41511 41512 41513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum094 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum094 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum094 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum095 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum095 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum096 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum096 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140587) =
      [(41511, 2), (41512, 2), (41513, 2)])

/-- Fully split scalar CSR row 140588, above 501133. -/
theorem row_140588 : ordinaryPi (FullData.A.row (140588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501133) := ⟨Elkies28.K28Q060.datum098.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140588 : Fin 149155) 501133
    Elkies28.K28Q060.datum098.translatedRoot Elkies28.K28Q060.datum099.translatedRoot Elkies28.K28Q060.datum100.translatedRoot
    Elkies28.K28Q060.datum098.exponent Elkies28.K28Q060.datum099.exponent Elkies28.K28Q060.datum100.exponent
    Elkies28.K28Q060.datum098.root Elkies28.K28Q060.datum099.root Elkies28.K28Q060.datum100.root
    41515 41516 41517
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum098 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum098 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41515, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum099 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum099 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41516, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum100 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum100 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41517, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140588) =
      [(41515, 2), (41516, 2), (41517, 2)])

/-- Fully split scalar CSR row 140589, above 501139. -/
theorem row_140589 : ordinaryPi (FullData.A.row (140589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501139) := ⟨Elkies28.K28Q060.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140589 : Fin 149155) 501139
    Elkies28.K28Q060.datum101.translatedRoot Elkies28.K28Q060.datum102.translatedRoot Elkies28.K28Q060.datum103.translatedRoot
    Elkies28.K28Q060.datum101.exponent Elkies28.K28Q060.datum102.exponent Elkies28.K28Q060.datum103.exponent
    Elkies28.K28Q060.datum101.root Elkies28.K28Q060.datum102.root Elkies28.K28Q060.datum103.root
    41518 41519 41520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum101 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum101 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum102 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum102 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum102 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum103 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum103 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum103 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140589) =
      [(41518, 2), (41519, 2), (41520, 2)])

/-- Fully split scalar CSR row 140590, above 501257. -/
theorem row_140590 : ordinaryPi (FullData.A.row (140590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501257) := ⟨Elkies28.K28Q060.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140590 : Fin 149155) 501257
    Elkies28.K28Q060.datum110.translatedRoot Elkies28.K28Q060.datum111.translatedRoot Elkies28.K28Q060.datum112.translatedRoot
    Elkies28.K28Q060.datum110.exponent Elkies28.K28Q060.datum111.exponent Elkies28.K28Q060.datum112.exponent
    Elkies28.K28Q060.datum110.root Elkies28.K28Q060.datum111.root Elkies28.K28Q060.datum112.root
    41527 41528 41529
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum110 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum110 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum111 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum111 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41528, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum112 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum112 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41529, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140590) =
      [(41527, 2), (41528, 2), (41529, 2)])

/-- Fully split scalar CSR row 140591, above 501317. -/
theorem row_140591 : ordinaryPi (FullData.A.row (140591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501317) := ⟨Elkies28.K28Q060.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140591 : Fin 149155) 501317
    Elkies28.K28Q060.datum115.translatedRoot Elkies28.K28Q060.datum116.translatedRoot Elkies28.K28Q060.datum117.translatedRoot
    Elkies28.K28Q060.datum115.exponent Elkies28.K28Q060.datum116.exponent Elkies28.K28Q060.datum117.exponent
    Elkies28.K28Q060.datum115.root Elkies28.K28Q060.datum116.root Elkies28.K28Q060.datum117.root
    41532 41533 41534
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum115 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum115 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum116 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum116 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum117 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum117 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41534, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140591) =
      [(41532, 2), (41533, 2), (41534, 2)])

/-- Fully split scalar CSR row 140592, above 501367. -/
theorem row_140592 : ordinaryPi (FullData.A.row (140592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501367) := ⟨Elkies28.K28Q060.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140592 : Fin 149155) 501367
    Elkies28.K28Q060.datum118.translatedRoot Elkies28.K28Q060.datum119.translatedRoot Elkies28.K28Q060.datum120.translatedRoot
    Elkies28.K28Q060.datum118.exponent Elkies28.K28Q060.datum119.exponent Elkies28.K28Q060.datum120.exponent
    Elkies28.K28Q060.datum118.root Elkies28.K28Q060.datum119.root Elkies28.K28Q060.datum120.root
    41535 41536 41537
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum118 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum118 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41535, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum119 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum119 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum120 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum120 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41537, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140592) =
      [(41535, 2), (41536, 2), (41537, 2)])

/-- Fully split scalar CSR row 140593, above 501383. -/
theorem row_140593 : ordinaryPi (FullData.A.row (140593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501383) := ⟨Elkies28.K28Q060.datum121.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140593 : Fin 149155) 501383
    Elkies28.K28Q060.datum121.translatedRoot Elkies28.K28Q060.datum122.translatedRoot Elkies28.K28Q060.datum123.translatedRoot
    Elkies28.K28Q060.datum121.exponent Elkies28.K28Q060.datum122.exponent Elkies28.K28Q060.datum123.exponent
    Elkies28.K28Q060.datum121.root Elkies28.K28Q060.datum122.root Elkies28.K28Q060.datum123.root
    41538 41539 41540
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum121 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum121 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum121 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41538, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum122 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum122 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum122 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41539, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum123 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum123 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum123 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41540, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140593) =
      [(41538, 2), (41539, 2), (41540, 2)])

/-- Fully split scalar CSR row 140594, above 501503. -/
theorem row_140594 : ordinaryPi (FullData.A.row (140594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501503) := ⟨Elkies28.K28Q060.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140594 : Fin 149155) 501503
    Elkies28.K28Q060.datum128.translatedRoot Elkies28.K28Q060.datum129.translatedRoot Elkies28.K28Q060.datum130.translatedRoot
    Elkies28.K28Q060.datum128.exponent Elkies28.K28Q060.datum129.exponent Elkies28.K28Q060.datum130.exponent
    Elkies28.K28Q060.datum128.root Elkies28.K28Q060.datum129.root Elkies28.K28Q060.datum130.root
    41545 41546 41547
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum128 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum128 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum129 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum129 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41546, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum130 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum130 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41547, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140594) =
      [(41545, 2), (41546, 2), (41547, 2)])

/-- Fully split scalar CSR row 140595, above 501563. -/
theorem row_140595 : ordinaryPi (FullData.A.row (140595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501563) := ⟨Elkies28.K28Q060.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140595 : Fin 149155) 501563
    Elkies28.K28Q060.datum131.translatedRoot Elkies28.K28Q060.datum132.translatedRoot Elkies28.K28Q060.datum133.translatedRoot
    Elkies28.K28Q060.datum131.exponent Elkies28.K28Q060.datum132.exponent Elkies28.K28Q060.datum133.exponent
    Elkies28.K28Q060.datum131.root Elkies28.K28Q060.datum132.root Elkies28.K28Q060.datum133.root
    41548 41549 41550
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum131 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum131 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum132 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum132 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum133 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum133 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41550, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140595) =
      [(41548, 2), (41549, 2), (41550, 2)])

/-- Fully split scalar CSR row 140596, above 501577. -/
theorem row_140596 : ordinaryPi (FullData.A.row (140596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501577) := ⟨Elkies28.K28Q060.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140596 : Fin 149155) 501577
    Elkies28.K28Q060.datum134.translatedRoot Elkies28.K28Q060.datum135.translatedRoot Elkies28.K28Q060.datum136.translatedRoot
    Elkies28.K28Q060.datum134.exponent Elkies28.K28Q060.datum135.exponent Elkies28.K28Q060.datum136.exponent
    Elkies28.K28Q060.datum134.root Elkies28.K28Q060.datum135.root Elkies28.K28Q060.datum136.root
    41551 41552 41553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum134 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum134 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum135 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum135 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum136 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum136 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140596) =
      [(41551, 2), (41552, 2), (41553, 2)])

/-- Fully split scalar CSR row 140597, above 501617. -/
theorem row_140597 : ordinaryPi (FullData.A.row (140597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501617) := ⟨Elkies28.K28Q060.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140597 : Fin 149155) 501617
    Elkies28.K28Q060.datum138.translatedRoot Elkies28.K28Q060.datum139.translatedRoot Elkies28.K28Q060.datum140.translatedRoot
    Elkies28.K28Q060.datum138.exponent Elkies28.K28Q060.datum139.exponent Elkies28.K28Q060.datum140.exponent
    Elkies28.K28Q060.datum138.root Elkies28.K28Q060.datum139.root Elkies28.K28Q060.datum140.root
    41555 41556 41557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum138 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum138 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum139 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum139 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum139 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum140 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum140 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140597) =
      [(41555, 2), (41556, 2), (41557, 2)])

/-- Fully split scalar CSR row 140598, above 501769. -/
theorem row_140598 : ordinaryPi (FullData.A.row (140598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501769) := ⟨Elkies28.K28Q060.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140598 : Fin 149155) 501769
    Elkies28.K28Q060.datum148.translatedRoot Elkies28.K28Q060.datum149.translatedRoot Elkies28.K28Q060.datum150.translatedRoot
    Elkies28.K28Q060.datum148.exponent Elkies28.K28Q060.datum149.exponent Elkies28.K28Q060.datum150.exponent
    Elkies28.K28Q060.datum148.root Elkies28.K28Q060.datum149.root Elkies28.K28Q060.datum150.root
    41565 41566 41567
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum148 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum148 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum149 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum149 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum150 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum150 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41567, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140598) =
      [(41565, 2), (41566, 2), (41567, 2)])

/-- Fully split scalar CSR row 140599, above 501803. -/
theorem row_140599 : ordinaryPi (FullData.A.row (140599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501803) := ⟨Elkies28.K28Q060.datum151.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140599 : Fin 149155) 501803
    Elkies28.K28Q060.datum151.translatedRoot Elkies28.K28Q060.datum152.translatedRoot Elkies28.K28Q060.datum153.translatedRoot
    Elkies28.K28Q060.datum151.exponent Elkies28.K28Q060.datum152.exponent Elkies28.K28Q060.datum153.exponent
    Elkies28.K28Q060.datum151.root Elkies28.K28Q060.datum152.root Elkies28.K28Q060.datum153.root
    41568 41569 41570
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum151 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum151 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum151 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum152 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum152 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum153 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum153 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41570, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140599) =
      [(41568, 2), (41569, 2), (41570, 2)])

/-- Fully split scalar CSR row 140600, above 501817. -/
theorem row_140600 : ordinaryPi (FullData.A.row (140600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501817) := ⟨Elkies28.K28Q060.datum154.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140600 : Fin 149155) 501817
    Elkies28.K28Q060.datum154.translatedRoot Elkies28.K28Q060.datum155.translatedRoot Elkies28.K28Q060.datum156.translatedRoot
    Elkies28.K28Q060.datum154.exponent Elkies28.K28Q060.datum155.exponent Elkies28.K28Q060.datum156.exponent
    Elkies28.K28Q060.datum154.root Elkies28.K28Q060.datum155.root Elkies28.K28Q060.datum156.root
    41571 41572 41573
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum154 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum154 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum155 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum155 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41572, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum156 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum156 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41573, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140600) =
      [(41571, 2), (41572, 2), (41573, 2)])

/-- Fully split scalar CSR row 140601, above 501931. -/
theorem row_140601 : ordinaryPi (FullData.A.row (140601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501931) := ⟨Elkies28.K28Q060.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140601 : Fin 149155) 501931
    Elkies28.K28Q060.datum161.translatedRoot Elkies28.K28Q060.datum162.translatedRoot Elkies28.K28Q060.datum163.translatedRoot
    Elkies28.K28Q060.datum161.exponent Elkies28.K28Q060.datum162.exponent Elkies28.K28Q060.datum163.exponent
    Elkies28.K28Q060.datum161.root Elkies28.K28Q060.datum162.root Elkies28.K28Q060.datum163.root
    41578 41579 41580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum161 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum161 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum162 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum162 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum163 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum163 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140601) =
      [(41578, 2), (41579, 2), (41580, 2)])

/-- Fully split scalar CSR row 140602, above 501947. -/
theorem row_140602 : ordinaryPi (FullData.A.row (140602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 501947) := ⟨Elkies28.K28Q060.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140602 : Fin 149155) 501947
    Elkies28.K28Q060.datum164.translatedRoot Elkies28.K28Q060.datum165.translatedRoot Elkies28.K28Q060.datum166.translatedRoot
    Elkies28.K28Q060.datum164.exponent Elkies28.K28Q060.datum165.exponent Elkies28.K28Q060.datum166.exponent
    Elkies28.K28Q060.datum164.root Elkies28.K28Q060.datum165.root Elkies28.K28Q060.datum166.root
    41581 41582 41583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum164 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum164 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum164 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum165 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum165 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum166 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum166 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum166 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140602) =
      [(41581, 2), (41582, 2), (41583, 2)])

/-- Fully split scalar CSR row 140603, above 502057. -/
theorem row_140603 : ordinaryPi (FullData.A.row (140603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 502057) := ⟨Elkies28.K28Q060.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140603 : Fin 149155) 502057
    Elkies28.K28Q060.datum173.translatedRoot Elkies28.K28Q060.datum174.translatedRoot Elkies28.K28Q060.datum175.translatedRoot
    Elkies28.K28Q060.datum173.exponent Elkies28.K28Q060.datum174.exponent Elkies28.K28Q060.datum175.exponent
    Elkies28.K28Q060.datum173.root Elkies28.K28Q060.datum174.root Elkies28.K28Q060.datum175.root
    41590 41591 41592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum173 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum173 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum174 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum174 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum175 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum175 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140603) =
      [(41590, 2), (41591, 2), (41592, 2)])

/-- Fully split scalar CSR row 140604, above 502087. -/
theorem row_140604 : ordinaryPi (FullData.A.row (140604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 502087) := ⟨Elkies28.K28Q060.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140604 : Fin 149155) 502087
    Elkies28.K28Q060.datum178.translatedRoot Elkies28.K28Q060.datum179.translatedRoot Elkies28.K28Q060.datum180.translatedRoot
    Elkies28.K28Q060.datum178.exponent Elkies28.K28Q060.datum179.exponent Elkies28.K28Q060.datum180.exponent
    Elkies28.K28Q060.datum178.root Elkies28.K28Q060.datum179.root Elkies28.K28Q060.datum180.root
    41595 41596 41597
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum178 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum178 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41595, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum179 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum179 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum180 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum180 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41597, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140604) =
      [(41595, 2), (41596, 2), (41597, 2)])

/-- Fully split scalar CSR row 140605, above 502093. -/
theorem row_140605 : ordinaryPi (FullData.A.row (140605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 502093) := ⟨Elkies28.K28Q060.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140605 : Fin 149155) 502093
    Elkies28.K28Q060.datum181.translatedRoot Elkies28.K28Q060.datum182.translatedRoot Elkies28.K28Q060.datum183.translatedRoot
    Elkies28.K28Q060.datum181.exponent Elkies28.K28Q060.datum182.exponent Elkies28.K28Q060.datum183.exponent
    Elkies28.K28Q060.datum181.root Elkies28.K28Q060.datum182.root Elkies28.K28Q060.datum183.root
    41598 41599 41600
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum181 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum181 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum181 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum182 ∈ Elkies28.K28C207.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum182 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41599, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum183 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum183 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41600, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140605) =
      [(41598, 2), (41599, 2), (41600, 2)])

/-- Fully split scalar CSR row 140606, above 502217. -/
theorem row_140606 : ordinaryPi (FullData.A.row (140606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 502217) := ⟨Elkies28.K28Q060.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140606 : Fin 149155) 502217
    Elkies28.K28Q060.datum186.translatedRoot Elkies28.K28Q060.datum187.translatedRoot Elkies28.K28Q060.datum188.translatedRoot
    Elkies28.K28Q060.datum186.exponent Elkies28.K28Q060.datum187.exponent Elkies28.K28Q060.datum188.exponent
    Elkies28.K28Q060.datum186.root Elkies28.K28Q060.datum187.root Elkies28.K28Q060.datum188.root
    41603 41604 41605
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum186 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum186 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41603, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum187 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum187 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum188 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum188 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum188 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41605, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140606) =
      [(41603, 2), (41604, 2), (41605, 2)])

/-- Fully split scalar CSR row 140607, above 502261. -/
theorem row_140607 : ordinaryPi (FullData.A.row (140607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 502261) := ⟨Elkies28.K28Q060.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140607 : Fin 149155) 502261
    Elkies28.K28Q060.datum191.translatedRoot Elkies28.K28Q060.datum192.translatedRoot Elkies28.K28Q060.datum193.translatedRoot
    Elkies28.K28Q060.datum191.exponent Elkies28.K28Q060.datum192.exponent Elkies28.K28Q060.datum193.exponent
    Elkies28.K28Q060.datum191.root Elkies28.K28Q060.datum192.root Elkies28.K28Q060.datum193.root
    41608 41609 41610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum191 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum191 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum192 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum192 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum193 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum193 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140607) =
      [(41608, 2), (41609, 2), (41610, 2)])

/-- Fully split scalar CSR row 140608, above 502591. -/
theorem row_140608 : ordinaryPi (FullData.A.row (140608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 502591) := ⟨Elkies28.K28Q060.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140608 : Fin 149155) 502591
    Elkies28.K28Q060.datum204.translatedRoot Elkies28.K28Q060.datum205.translatedRoot Elkies28.K28Q060.datum206.translatedRoot
    Elkies28.K28Q060.datum204.exponent Elkies28.K28Q060.datum205.exponent Elkies28.K28Q060.datum206.exponent
    Elkies28.K28Q060.datum204.root Elkies28.K28Q060.datum205.root Elkies28.K28Q060.datum206.root
    41621 41622 41623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum204 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum204 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum205 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum205 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum206 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum206 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140608) =
      [(41621, 2), (41622, 2), (41623, 2)])

/-- Fully split scalar CSR row 140609, above 502703. -/
theorem row_140609 : ordinaryPi (FullData.A.row (140609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 502703) := ⟨Elkies28.K28Q060.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140609 : Fin 149155) 502703
    Elkies28.K28Q060.datum214.translatedRoot Elkies28.K28Q060.datum215.translatedRoot Elkies28.K28Q060.datum216.translatedRoot
    Elkies28.K28Q060.datum214.exponent Elkies28.K28Q060.datum215.exponent Elkies28.K28Q060.datum216.exponent
    Elkies28.K28Q060.datum214.root Elkies28.K28Q060.datum215.root Elkies28.K28Q060.datum216.root
    41631 41632 41633
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum214 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum214 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum214 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum215 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum215 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum215 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41632, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum216 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum216 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum216 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41633, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140609) =
      [(41631, 2), (41632, 2), (41633, 2)])

/-- Fully split scalar CSR row 140610, above 502861. -/
theorem row_140610 : ordinaryPi (FullData.A.row (140610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 502861) := ⟨Elkies28.K28Q060.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140610 : Fin 149155) 502861
    Elkies28.K28Q060.datum223.translatedRoot Elkies28.K28Q060.datum224.translatedRoot Elkies28.K28Q060.datum225.translatedRoot
    Elkies28.K28Q060.datum223.exponent Elkies28.K28Q060.datum224.exponent Elkies28.K28Q060.datum225.exponent
    Elkies28.K28Q060.datum223.root Elkies28.K28Q060.datum224.root Elkies28.K28Q060.datum225.root
    41640 41641 41642
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum223 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum223 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41640, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum224 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum224 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum225 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum225 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41642, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140610) =
      [(41640, 2), (41641, 2), (41642, 2)])

/-- Fully split scalar CSR row 140611, above 502883. -/
theorem row_140611 : ordinaryPi (FullData.A.row (140611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 502883) := ⟨Elkies28.K28Q060.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140611 : Fin 149155) 502883
    Elkies28.K28Q060.datum226.translatedRoot Elkies28.K28Q060.datum227.translatedRoot Elkies28.K28Q060.datum228.translatedRoot
    Elkies28.K28Q060.datum226.exponent Elkies28.K28Q060.datum227.exponent Elkies28.K28Q060.datum228.exponent
    Elkies28.K28Q060.datum226.root Elkies28.K28Q060.datum227.root Elkies28.K28Q060.datum228.root
    41643 41644 41645
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum226 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum226 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41643, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum227 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum227 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41644, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum228 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum228 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41645, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140611) =
      [(41643, 2), (41644, 2), (41645, 2)])

/-- Fully split scalar CSR row 140612, above 503017. -/
theorem row_140612 : ordinaryPi (FullData.A.row (140612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503017) := ⟨Elkies28.K28Q060.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140612 : Fin 149155) 503017
    Elkies28.K28Q060.datum232.translatedRoot Elkies28.K28Q060.datum233.translatedRoot Elkies28.K28Q060.datum234.translatedRoot
    Elkies28.K28Q060.datum232.exponent Elkies28.K28Q060.datum233.exponent Elkies28.K28Q060.datum234.exponent
    Elkies28.K28Q060.datum232.root Elkies28.K28Q060.datum233.root Elkies28.K28Q060.datum234.root
    41649 41650 41651
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum232 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum232 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum232 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum233 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum233 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum233 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum234 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum234 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum234 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41651, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140612) =
      [(41649, 2), (41650, 2), (41651, 2)])

/-- Fully split scalar CSR row 140613, above 503197. -/
theorem row_140613 : ordinaryPi (FullData.A.row (140613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503197) := ⟨Elkies28.K28Q060.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140613 : Fin 149155) 503197
    Elkies28.K28Q060.datum239.translatedRoot Elkies28.K28Q060.datum240.translatedRoot Elkies28.K28Q060.datum241.translatedRoot
    Elkies28.K28Q060.datum239.exponent Elkies28.K28Q060.datum240.exponent Elkies28.K28Q060.datum241.exponent
    Elkies28.K28Q060.datum239.root Elkies28.K28Q060.datum240.root Elkies28.K28Q060.datum241.root
    41656 41657 41658
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum239 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum239 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum239 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41656, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum240 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum240 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum240 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41657, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum241 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum241 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum241 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41658, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140613) =
      [(41656, 2), (41657, 2), (41658, 2)])

/-- Fully split scalar CSR row 140614, above 503287. -/
theorem row_140614 : ordinaryPi (FullData.A.row (140614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503287) := ⟨Elkies28.K28Q060.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140614 : Fin 149155) 503287
    Elkies28.K28Q060.datum247.translatedRoot Elkies28.K28Q060.datum248.translatedRoot Elkies28.K28Q060.datum249.translatedRoot
    Elkies28.K28Q060.datum247.exponent Elkies28.K28Q060.datum248.exponent Elkies28.K28Q060.datum249.exponent
    Elkies28.K28Q060.datum247.root Elkies28.K28Q060.datum248.root Elkies28.K28Q060.datum249.root
    41664 41665 41666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum247 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum247 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum247 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum248 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum248 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum248 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum249 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum249 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140614) =
      [(41664, 2), (41665, 2), (41666, 2)])

/-- Fully split scalar CSR row 140615, above 503339. -/
theorem row_140615 : ordinaryPi (FullData.A.row (140615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503339) := ⟨Elkies28.K28Q060.datum252.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140615 : Fin 149155) 503339
    Elkies28.K28Q060.datum252.translatedRoot Elkies28.K28Q060.datum253.translatedRoot Elkies28.K28Q060.datum254.translatedRoot
    Elkies28.K28Q060.datum252.exponent Elkies28.K28Q060.datum253.exponent Elkies28.K28Q060.datum254.exponent
    Elkies28.K28Q060.datum252.root Elkies28.K28Q060.datum253.root Elkies28.K28Q060.datum254.root
    41669 41670 41671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum252 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum252 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum252 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum253 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum253 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum253 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum254 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum254 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140615) =
      [(41669, 2), (41670, 2), (41671, 2)])

/-- Fully split scalar CSR row 140616, above 503407. -/
theorem row_140616 : ordinaryPi (FullData.A.row (140616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503407) := ⟨Elkies28.K28Q060.datum257.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140616 : Fin 149155) 503407
    Elkies28.K28Q060.datum257.translatedRoot Elkies28.K28Q060.datum258.translatedRoot Elkies28.K28Q060.datum259.translatedRoot
    Elkies28.K28Q060.datum257.exponent Elkies28.K28Q060.datum258.exponent Elkies28.K28Q060.datum259.exponent
    Elkies28.K28Q060.datum257.root Elkies28.K28Q060.datum258.root Elkies28.K28Q060.datum259.root
    41674 41675 41676
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum257 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum257 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum257 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum258 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum258 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum258 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum258 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum258 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41675, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum259 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum259 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum259 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41676, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140616) =
      [(41674, 2), (41675, 2), (41676, 2)])

/-- Fully split scalar CSR row 140617, above 503413. -/
theorem row_140617 : ordinaryPi (FullData.A.row (140617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503413) := ⟨Elkies28.K28Q060.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140617 : Fin 149155) 503413
    Elkies28.K28Q060.datum260.translatedRoot Elkies28.K28Q060.datum261.translatedRoot Elkies28.K28Q060.datum262.translatedRoot
    Elkies28.K28Q060.datum260.exponent Elkies28.K28Q060.datum261.exponent Elkies28.K28Q060.datum262.exponent
    Elkies28.K28Q060.datum260.root Elkies28.K28Q060.datum261.root Elkies28.K28Q060.datum262.root
    41677 41678 41679
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum260 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum260 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum260 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum261 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum261 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum261 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41678, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum262 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum262 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum262 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41679, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140617) =
      [(41677, 2), (41678, 2), (41679, 2)])

/-- Fully split scalar CSR row 140618, above 503431. -/
theorem row_140618 : ordinaryPi (FullData.A.row (140618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503431) := ⟨Elkies28.K28Q060.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140618 : Fin 149155) 503431
    Elkies28.K28Q060.datum264.translatedRoot Elkies28.K28Q060.datum265.translatedRoot Elkies28.K28Q060.datum266.translatedRoot
    Elkies28.K28Q060.datum264.exponent Elkies28.K28Q060.datum265.exponent Elkies28.K28Q060.datum266.exponent
    Elkies28.K28Q060.datum264.root Elkies28.K28Q060.datum265.root Elkies28.K28Q060.datum266.root
    41681 41682 41683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum264 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum264 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum264 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum265 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum265 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum265 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum266 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum266 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum266 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140618) =
      [(41681, 2), (41682, 2), (41683, 2)])

/-- Fully split scalar CSR row 140619, above 503653. -/
theorem row_140619 : ordinaryPi (FullData.A.row (140619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503653) := ⟨Elkies28.K28Q060.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140619 : Fin 149155) 503653
    Elkies28.K28Q060.datum273.translatedRoot Elkies28.K28Q060.datum274.translatedRoot Elkies28.K28Q060.datum275.translatedRoot
    Elkies28.K28Q060.datum273.exponent Elkies28.K28Q060.datum274.exponent Elkies28.K28Q060.datum275.exponent
    Elkies28.K28Q060.datum273.root Elkies28.K28Q060.datum274.root Elkies28.K28Q060.datum275.root
    41690 41691 41692
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum273 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum273 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum274 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum274 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41691, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum275 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum275 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41692, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140619) =
      [(41690, 2), (41691, 2), (41692, 2)])

/-- Fully split scalar CSR row 140620, above 503753. -/
theorem row_140620 : ordinaryPi (FullData.A.row (140620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503753) := ⟨Elkies28.K28Q060.datum278.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140620 : Fin 149155) 503753
    Elkies28.K28Q060.datum278.translatedRoot Elkies28.K28Q060.datum279.translatedRoot Elkies28.K28Q060.datum280.translatedRoot
    Elkies28.K28Q060.datum278.exponent Elkies28.K28Q060.datum279.exponent Elkies28.K28Q060.datum280.exponent
    Elkies28.K28Q060.datum278.root Elkies28.K28Q060.datum279.root Elkies28.K28Q060.datum280.root
    41695 41696 41697
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum278 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum278 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum279 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum279 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum279 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum280 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum280 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum280 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41697, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140620) =
      [(41695, 2), (41696, 2), (41697, 2)])

/-- Fully split scalar CSR row 140621, above 503777. -/
theorem row_140621 : ordinaryPi (FullData.A.row (140621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503777) := ⟨Elkies28.K28Q060.datum282.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140621 : Fin 149155) 503777
    Elkies28.K28Q060.datum282.translatedRoot Elkies28.K28Q060.datum283.translatedRoot Elkies28.K28Q060.datum284.translatedRoot
    Elkies28.K28Q060.datum282.exponent Elkies28.K28Q060.datum283.exponent Elkies28.K28Q060.datum284.exponent
    Elkies28.K28Q060.datum282.root Elkies28.K28Q060.datum283.root Elkies28.K28Q060.datum284.root
    41699 41700 41701
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum282 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum282 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum282 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum282 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum282 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum283 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum283 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum283 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum284 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum284 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum284 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41701, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140621) =
      [(41699, 2), (41700, 2), (41701, 2)])

/-- Fully split scalar CSR row 140622, above 503851. -/
theorem row_140622 : ordinaryPi (FullData.A.row (140622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503851) := ⟨Elkies28.K28Q060.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140622 : Fin 149155) 503851
    Elkies28.K28Q060.datum288.translatedRoot Elkies28.K28Q060.datum289.translatedRoot Elkies28.K28Q060.datum290.translatedRoot
    Elkies28.K28Q060.datum288.exponent Elkies28.K28Q060.datum289.exponent Elkies28.K28Q060.datum290.exponent
    Elkies28.K28Q060.datum288.root Elkies28.K28Q060.datum289.root Elkies28.K28Q060.datum290.root
    41705 41706 41707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum288 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum288 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum288 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum289 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum289 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum289 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum290 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum290 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum290 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140622) =
      [(41705, 2), (41706, 2), (41707, 2)])

/-- Fully split scalar CSR row 140623, above 503879. -/
theorem row_140623 : ordinaryPi (FullData.A.row (140623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503879) := ⟨Elkies28.K28Q060.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140623 : Fin 149155) 503879
    Elkies28.K28Q060.datum292.translatedRoot Elkies28.K28Q060.datum293.translatedRoot Elkies28.K28Q060.datum294.translatedRoot
    Elkies28.K28Q060.datum292.exponent Elkies28.K28Q060.datum293.exponent Elkies28.K28Q060.datum294.exponent
    Elkies28.K28Q060.datum292.root Elkies28.K28Q060.datum293.root Elkies28.K28Q060.datum294.root
    41709 41710 41711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum292 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum292 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum292 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum293 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum293 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum294 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum294 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140623) =
      [(41709, 2), (41710, 2), (41711, 2)])

/-- Fully split scalar CSR row 140624, above 503983. -/
theorem row_140624 : ordinaryPi (FullData.A.row (140624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 503983) := ⟨Elkies28.K28Q060.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140624 : Fin 149155) 503983
    Elkies28.K28Q060.datum301.translatedRoot Elkies28.K28Q060.datum302.translatedRoot Elkies28.K28Q060.datum303.translatedRoot
    Elkies28.K28Q060.datum301.exponent Elkies28.K28Q060.datum302.exponent Elkies28.K28Q060.datum303.exponent
    Elkies28.K28Q060.datum301.root Elkies28.K28Q060.datum302.root Elkies28.K28Q060.datum303.root
    41718 41719 41720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum301 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum301 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum302 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum302 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum302 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum303 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum303 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140624) =
      [(41718, 2), (41719, 2), (41720, 2)])

/-- Fully split scalar CSR row 140625, above 504061. -/
theorem row_140625 : ordinaryPi (FullData.A.row (140625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504061) := ⟨Elkies28.K28Q060.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140625 : Fin 149155) 504061
    Elkies28.K28Q060.datum308.translatedRoot Elkies28.K28Q060.datum309.translatedRoot Elkies28.K28Q060.datum310.translatedRoot
    Elkies28.K28Q060.datum308.exponent Elkies28.K28Q060.datum309.exponent Elkies28.K28Q060.datum310.exponent
    Elkies28.K28Q060.datum308.root Elkies28.K28Q060.datum309.root Elkies28.K28Q060.datum310.root
    41725 41726 41727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum308 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum308 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum308 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum309 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum309 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum310 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum310 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140625) =
      [(41725, 2), (41726, 2), (41727, 2)])

/-- Fully split scalar CSR row 140626, above 504197. -/
theorem row_140626 : ordinaryPi (FullData.A.row (140626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504197) := ⟨Elkies28.K28Q060.datum316.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140626 : Fin 149155) 504197
    Elkies28.K28Q060.datum316.translatedRoot Elkies28.K28Q060.datum317.translatedRoot Elkies28.K28Q060.datum318.translatedRoot
    Elkies28.K28Q060.datum316.exponent Elkies28.K28Q060.datum317.exponent Elkies28.K28Q060.datum318.exponent
    Elkies28.K28Q060.datum316.root Elkies28.K28Q060.datum317.root Elkies28.K28Q060.datum318.root
    41733 41734 41735
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum316 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum316 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum316 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41733, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum317 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum317 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum317 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum318 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum318 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum318 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41735, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140626) =
      [(41733, 2), (41734, 2), (41735, 2)])

/-- Fully split scalar CSR row 140627, above 504209. -/
theorem row_140627 : ordinaryPi (FullData.A.row (140627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504209) := ⟨Elkies28.K28Q060.datum319.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140627 : Fin 149155) 504209
    Elkies28.K28Q060.datum319.translatedRoot Elkies28.K28Q060.datum320.translatedRoot Elkies28.K28Q060.datum321.translatedRoot
    Elkies28.K28Q060.datum319.exponent Elkies28.K28Q060.datum320.exponent Elkies28.K28Q060.datum321.exponent
    Elkies28.K28Q060.datum319.root Elkies28.K28Q060.datum320.root Elkies28.K28Q060.datum321.root
    41736 41737 41738
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum319 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum319 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum319 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum320 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum320 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum321 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum321 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41738, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140627) =
      [(41736, 2), (41737, 2), (41738, 2)])

/-- Fully split scalar CSR row 140628, above 504311. -/
theorem row_140628 : ordinaryPi (FullData.A.row (140628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504311) := ⟨Elkies28.K28Q060.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140628 : Fin 149155) 504311
    Elkies28.K28Q060.datum326.translatedRoot Elkies28.K28Q060.datum327.translatedRoot Elkies28.K28Q060.datum328.translatedRoot
    Elkies28.K28Q060.datum326.exponent Elkies28.K28Q060.datum327.exponent Elkies28.K28Q060.datum328.exponent
    Elkies28.K28Q060.datum326.root Elkies28.K28Q060.datum327.root Elkies28.K28Q060.datum328.root
    41743 41744 41745
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum326 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum326 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum327 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum327 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum328 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum328 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum328 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41745, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140628) =
      [(41743, 2), (41744, 2), (41745, 2)])

/-- Fully split scalar CSR row 140629, above 504359. -/
theorem row_140629 : ordinaryPi (FullData.A.row (140629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504359) := ⟨Elkies28.K28Q060.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140629 : Fin 149155) 504359
    Elkies28.K28Q060.datum330.translatedRoot Elkies28.K28Q060.datum331.translatedRoot Elkies28.K28Q060.datum332.translatedRoot
    Elkies28.K28Q060.datum330.exponent Elkies28.K28Q060.datum331.exponent Elkies28.K28Q060.datum332.exponent
    Elkies28.K28Q060.datum330.root Elkies28.K28Q060.datum331.root Elkies28.K28Q060.datum332.root
    41747 41748 41749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum330 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum330 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum330 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum331 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum331 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum331 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum332 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum332 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140629) =
      [(41747, 2), (41748, 2), (41749, 2)])

/-- Fully split scalar CSR row 140630, above 504479. -/
theorem row_140630 : ordinaryPi (FullData.A.row (140630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504479) := ⟨Elkies28.K28Q060.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140630 : Fin 149155) 504479
    Elkies28.K28Q060.datum338.translatedRoot Elkies28.K28Q060.datum339.translatedRoot Elkies28.K28Q060.datum340.translatedRoot
    Elkies28.K28Q060.datum338.exponent Elkies28.K28Q060.datum339.exponent Elkies28.K28Q060.datum340.exponent
    Elkies28.K28Q060.datum338.root Elkies28.K28Q060.datum339.root Elkies28.K28Q060.datum340.root
    41755 41756 41757
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum338 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum338 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum338 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41755, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum339 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum339 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum339 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum340 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum340 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41757, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140630) =
      [(41755, 2), (41756, 2), (41757, 2)])

/-- Fully split scalar CSR row 140631, above 504521. -/
theorem row_140631 : ordinaryPi (FullData.A.row (140631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504521) := ⟨Elkies28.K28Q060.datum341.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140631 : Fin 149155) 504521
    Elkies28.K28Q060.datum341.translatedRoot Elkies28.K28Q060.datum342.translatedRoot Elkies28.K28Q060.datum343.translatedRoot
    Elkies28.K28Q060.datum341.exponent Elkies28.K28Q060.datum342.exponent Elkies28.K28Q060.datum343.exponent
    Elkies28.K28Q060.datum341.root Elkies28.K28Q060.datum342.root Elkies28.K28Q060.datum343.root
    41758 41759 41760
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum341 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum341 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum342 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum342 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41759, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum343 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum343 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum343 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41760, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140631) =
      [(41758, 2), (41759, 2), (41760, 2)])

/-- Fully split scalar CSR row 140632, above 504619. -/
theorem row_140632 : ordinaryPi (FullData.A.row (140632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504619) := ⟨Elkies28.K28Q060.datum349.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140632 : Fin 149155) 504619
    Elkies28.K28Q060.datum349.translatedRoot Elkies28.K28Q060.datum350.translatedRoot Elkies28.K28Q060.datum351.translatedRoot
    Elkies28.K28Q060.datum349.exponent Elkies28.K28Q060.datum350.exponent Elkies28.K28Q060.datum351.exponent
    Elkies28.K28Q060.datum349.root Elkies28.K28Q060.datum350.root Elkies28.K28Q060.datum351.root
    41766 41767 41768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum349 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum349 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum349 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum350 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum350 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum350 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum351 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum351 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum351 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140632) =
      [(41766, 2), (41767, 2), (41768, 2)])

/-- Fully split scalar CSR row 140633, above 504667. -/
theorem row_140633 : ordinaryPi (FullData.A.row (140633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504667) := ⟨Elkies28.K28Q060.datum354.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140633 : Fin 149155) 504667
    Elkies28.K28Q060.datum354.translatedRoot Elkies28.K28Q060.datum355.translatedRoot Elkies28.K28Q060.datum356.translatedRoot
    Elkies28.K28Q060.datum354.exponent Elkies28.K28Q060.datum355.exponent Elkies28.K28Q060.datum356.exponent
    Elkies28.K28Q060.datum354.root Elkies28.K28Q060.datum355.root Elkies28.K28Q060.datum356.root
    41771 41772 41773
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum354 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum354 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum354 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41771, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum355 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum355 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum356 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum356 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41773, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140633) =
      [(41771, 2), (41772, 2), (41773, 2)])

/-- Fully split scalar CSR row 140634, above 504787. -/
theorem row_140634 : ordinaryPi (FullData.A.row (140634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504787) := ⟨Elkies28.K28Q060.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140634 : Fin 149155) 504787
    Elkies28.K28Q060.datum361.translatedRoot Elkies28.K28Q060.datum362.translatedRoot Elkies28.K28Q060.datum363.translatedRoot
    Elkies28.K28Q060.datum361.exponent Elkies28.K28Q060.datum362.exponent Elkies28.K28Q060.datum363.exponent
    Elkies28.K28Q060.datum361.root Elkies28.K28Q060.datum362.root Elkies28.K28Q060.datum363.root
    41778 41779 41780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum361 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum361 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum362 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum362 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum363 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum363 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140634) =
      [(41778, 2), (41779, 2), (41780, 2)])

/-- Fully split scalar CSR row 140635, above 504851. -/
theorem row_140635 : ordinaryPi (FullData.A.row (140635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504851) := ⟨Elkies28.K28Q060.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140635 : Fin 149155) 504851
    Elkies28.K28Q060.datum367.translatedRoot Elkies28.K28Q060.datum368.translatedRoot Elkies28.K28Q060.datum369.translatedRoot
    Elkies28.K28Q060.datum367.exponent Elkies28.K28Q060.datum368.exponent Elkies28.K28Q060.datum369.exponent
    Elkies28.K28Q060.datum367.root Elkies28.K28Q060.datum368.root Elkies28.K28Q060.datum369.root
    41784 41785 41786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum367 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum367 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum367 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum368 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum368 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum368 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum369 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum369 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140635) =
      [(41784, 2), (41785, 2), (41786, 2)])

/-- Fully split scalar CSR row 140636, above 504871. -/
theorem row_140636 : ordinaryPi (FullData.A.row (140636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504871) := ⟨Elkies28.K28Q060.datum371.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140636 : Fin 149155) 504871
    Elkies28.K28Q060.datum371.translatedRoot Elkies28.K28Q060.datum372.translatedRoot Elkies28.K28Q060.datum373.translatedRoot
    Elkies28.K28Q060.datum371.exponent Elkies28.K28Q060.datum372.exponent Elkies28.K28Q060.datum373.exponent
    Elkies28.K28Q060.datum371.root Elkies28.K28Q060.datum372.root Elkies28.K28Q060.datum373.root
    41788 41789 41790
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum371 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum371 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41788, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum372 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum372 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum372 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum373 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum373 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41790, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140636) =
      [(41788, 2), (41789, 2), (41790, 2)])

/-- Fully split scalar CSR row 140637, above 504983. -/
theorem row_140637 : ordinaryPi (FullData.A.row (140637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504983) := ⟨Elkies28.K28Q060.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140637 : Fin 149155) 504983
    Elkies28.K28Q060.datum379.translatedRoot Elkies28.K28Q060.datum380.translatedRoot Elkies28.K28Q060.datum381.translatedRoot
    Elkies28.K28Q060.datum379.exponent Elkies28.K28Q060.datum380.exponent Elkies28.K28Q060.datum381.exponent
    Elkies28.K28Q060.datum379.root Elkies28.K28Q060.datum380.root Elkies28.K28Q060.datum381.root
    41796 41797 41798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum379 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum379 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum379 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum380 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum380 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum380 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum381 ∈ Elkies28.K28C208.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum381 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum381 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140637) =
      [(41796, 2), (41797, 2), (41798, 2)])

/-- Fully split scalar CSR row 140638, above 504991. -/
theorem row_140638 : ordinaryPi (FullData.A.row (140638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 504991) := ⟨Elkies28.K28Q060.datum383.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140638 : Fin 149155) 504991
    Elkies28.K28Q060.datum383.translatedRoot Elkies28.K28Q060.datum384.translatedRoot Elkies28.K28Q060.datum385.translatedRoot
    Elkies28.K28Q060.datum383.exponent Elkies28.K28Q060.datum384.exponent Elkies28.K28Q060.datum385.exponent
    Elkies28.K28Q060.datum383.root Elkies28.K28Q060.datum384.root Elkies28.K28Q060.datum385.root
    41800 41801 41802
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum383 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum383 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41800, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum384 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum384 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum385 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum385 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum385 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41802, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140638) =
      [(41800, 2), (41801, 2), (41802, 2)])

/-- Fully split scalar CSR row 140639, above 505061. -/
theorem row_140639 : ordinaryPi (FullData.A.row (140639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505061) := ⟨Elkies28.K28Q060.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140639 : Fin 149155) 505061
    Elkies28.K28Q060.datum389.translatedRoot Elkies28.K28Q060.datum390.translatedRoot Elkies28.K28Q060.datum391.translatedRoot
    Elkies28.K28Q060.datum389.exponent Elkies28.K28Q060.datum390.exponent Elkies28.K28Q060.datum391.exponent
    Elkies28.K28Q060.datum389.root Elkies28.K28Q060.datum390.root Elkies28.K28Q060.datum391.root
    41806 41807 41808
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum389 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum389 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41806, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum390 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum390 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum391 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum391 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum391 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41808, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140639) =
      [(41806, 2), (41807, 2), (41808, 2)])

/-- Fully split scalar CSR row 140640, above 505111. -/
theorem row_140640 : ordinaryPi (FullData.A.row (140640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505111) := ⟨Elkies28.K28Q060.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140640 : Fin 149155) 505111
    Elkies28.K28Q060.datum394.translatedRoot Elkies28.K28Q060.datum395.translatedRoot Elkies28.K28Q060.datum396.translatedRoot
    Elkies28.K28Q060.datum394.exponent Elkies28.K28Q060.datum395.exponent Elkies28.K28Q060.datum396.exponent
    Elkies28.K28Q060.datum394.root Elkies28.K28Q060.datum395.root Elkies28.K28Q060.datum396.root
    41811 41812 41813
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum394 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum394 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum394 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41811, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum395 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum395 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum395 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum396 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum396 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41813, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140640) =
      [(41811, 2), (41812, 2), (41813, 2)])

/-- Fully split scalar CSR row 140641, above 505117. -/
theorem row_140641 : ordinaryPi (FullData.A.row (140641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505117) := ⟨Elkies28.K28Q060.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140641 : Fin 149155) 505117
    Elkies28.K28Q060.datum397.translatedRoot Elkies28.K28Q060.datum398.translatedRoot Elkies28.K28Q060.datum399.translatedRoot
    Elkies28.K28Q060.datum397.exponent Elkies28.K28Q060.datum398.exponent Elkies28.K28Q060.datum399.exponent
    Elkies28.K28Q060.datum397.root Elkies28.K28Q060.datum398.root Elkies28.K28Q060.datum399.root
    41814 41815 41816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum397 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum397 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum398 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum398 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum399 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum399 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum399 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140641) =
      [(41814, 2), (41815, 2), (41816, 2)])

/-- Fully split scalar CSR row 140642, above 505159. -/
theorem row_140642 : ordinaryPi (FullData.A.row (140642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505159) := ⟨Elkies28.K28Q061.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140642 : Fin 149155) 505159
    Elkies28.K28Q061.datum002.translatedRoot Elkies28.K28Q061.datum003.translatedRoot Elkies28.K28Q061.datum004.translatedRoot
    Elkies28.K28Q061.datum002.exponent Elkies28.K28Q061.datum003.exponent Elkies28.K28Q061.datum004.exponent
    Elkies28.K28Q061.datum002.root Elkies28.K28Q061.datum003.root Elkies28.K28Q061.datum004.root
    41819 41820 41821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum002 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum002 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum003 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum003 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum004 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum004 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum004 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140642) =
      [(41819, 2), (41820, 2), (41821, 2)])

/-- Fully split scalar CSR row 140643, above 505321. -/
theorem row_140643 : ordinaryPi (FullData.A.row (140643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505321) := ⟨Elkies28.K28Q061.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140643 : Fin 149155) 505321
    Elkies28.K28Q061.datum012.translatedRoot Elkies28.K28Q061.datum013.translatedRoot Elkies28.K28Q061.datum014.translatedRoot
    Elkies28.K28Q061.datum012.exponent Elkies28.K28Q061.datum013.exponent Elkies28.K28Q061.datum014.exponent
    Elkies28.K28Q061.datum012.root Elkies28.K28Q061.datum013.root Elkies28.K28Q061.datum014.root
    41829 41830 41831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum012 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum012 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum012 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum013 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum013 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum013 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum014 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum014 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140643) =
      [(41829, 2), (41830, 2), (41831, 2)])

/-- Fully split scalar CSR row 140644, above 505357. -/
theorem row_140644 : ordinaryPi (FullData.A.row (140644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505357) := ⟨Elkies28.K28Q061.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140644 : Fin 149155) 505357
    Elkies28.K28Q061.datum016.translatedRoot Elkies28.K28Q061.datum017.translatedRoot Elkies28.K28Q061.datum018.translatedRoot
    Elkies28.K28Q061.datum016.exponent Elkies28.K28Q061.datum017.exponent Elkies28.K28Q061.datum018.exponent
    Elkies28.K28Q061.datum016.root Elkies28.K28Q061.datum017.root Elkies28.K28Q061.datum018.root
    41833 41834 41835
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum016 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum016 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41833, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum017 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum017 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum017 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum018 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum018 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum018 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41835, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140644) =
      [(41833, 2), (41834, 2), (41835, 2)])

/-- Fully split scalar CSR row 140645, above 505469. -/
theorem row_140645 : ordinaryPi (FullData.A.row (140645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 505469) := ⟨Elkies28.K28Q061.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140645 : Fin 149155) 505469
    Elkies28.K28Q061.datum023.translatedRoot Elkies28.K28Q061.datum024.translatedRoot Elkies28.K28Q061.datum025.translatedRoot
    Elkies28.K28Q061.datum023.exponent Elkies28.K28Q061.datum024.exponent Elkies28.K28Q061.datum025.exponent
    Elkies28.K28Q061.datum023.root Elkies28.K28Q061.datum024.root Elkies28.K28Q061.datum025.root
    41840 41841 41842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum023 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum023 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum023 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum024 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum024 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum024 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum025 ∈ Elkies28.K28C209.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum025 ∈ Elkies28.K28T00N026.rawData := by
        rw [Elkies28.K28T00N026.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum025 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q061.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140645) =
      [(41840, 2), (41841, 2), (41842, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
