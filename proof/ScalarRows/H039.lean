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
/-- Fully split scalar CSR row 137546, above 265717. -/
theorem row_137546 : ordinaryPi (FullData.A.row (137546 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265717) := ⟨Elkies28.K28Q014.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137546 : Fin 149155) 265717
    Elkies28.K28Q014.datum264.translatedRoot Elkies28.K28Q014.datum265.translatedRoot Elkies28.K28Q014.datum266.translatedRoot
    Elkies28.K28Q014.datum264.exponent Elkies28.K28Q014.datum265.exponent Elkies28.K28Q014.datum266.exponent
    Elkies28.K28Q014.datum264.root Elkies28.K28Q014.datum265.root Elkies28.K28Q014.datum266.root
    23281 23282 23283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum264 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum264 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum265 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum265 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum266 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum266 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137546) =
      [(23281, 2), (23282, 2), (23283, 2)])

/-- Fully split scalar CSR row 137547, above 265739. -/
theorem row_137547 : ordinaryPi (FullData.A.row (137547 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265739) := ⟨Elkies28.K28Q014.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137547 : Fin 149155) 265739
    Elkies28.K28Q014.datum268.translatedRoot Elkies28.K28Q014.datum269.translatedRoot Elkies28.K28Q014.datum270.translatedRoot
    Elkies28.K28Q014.datum268.exponent Elkies28.K28Q014.datum269.exponent Elkies28.K28Q014.datum270.exponent
    Elkies28.K28Q014.datum268.root Elkies28.K28Q014.datum269.root Elkies28.K28Q014.datum270.root
    23285 23286 23287
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum268 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum268 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum268 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum269 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum269 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23286, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum270 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum270 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23287, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137547) =
      [(23285, 2), (23286, 2), (23287, 2)])

/-- Fully split scalar CSR row 137548, above 265819. -/
theorem row_137548 : ordinaryPi (FullData.A.row (137548 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265819) := ⟨Elkies28.K28Q014.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137548 : Fin 149155) 265819
    Elkies28.K28Q014.datum276.translatedRoot Elkies28.K28Q014.datum277.translatedRoot Elkies28.K28Q014.datum278.translatedRoot
    Elkies28.K28Q014.datum276.exponent Elkies28.K28Q014.datum277.exponent Elkies28.K28Q014.datum278.exponent
    Elkies28.K28Q014.datum276.root Elkies28.K28Q014.datum277.root Elkies28.K28Q014.datum278.root
    23293 23294 23295
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum276 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum276 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum276 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum277 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum277 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23294, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum278 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum278 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23295, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137548) =
      [(23293, 2), (23294, 2), (23295, 2)])

/-- Fully split scalar CSR row 137549, above 265847. -/
theorem row_137549 : ordinaryPi (FullData.A.row (137549 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 265847) := ⟨Elkies28.K28Q014.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137549 : Fin 149155) 265847
    Elkies28.K28Q014.datum279.translatedRoot Elkies28.K28Q014.datum280.translatedRoot Elkies28.K28Q014.datum281.translatedRoot
    Elkies28.K28Q014.datum279.exponent Elkies28.K28Q014.datum280.exponent Elkies28.K28Q014.datum281.exponent
    Elkies28.K28Q014.datum279.root Elkies28.K28Q014.datum280.root Elkies28.K28Q014.datum281.root
    23296 23297 23298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum279 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum279 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum280 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum280 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum280 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum281 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum281 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum281 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137549) =
      [(23296, 2), (23297, 2), (23298, 2)])

/-- Fully split scalar CSR row 137550, above 266023. -/
theorem row_137550 : ordinaryPi (FullData.A.row (137550 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266023) := ⟨Elkies28.K28Q014.datum289.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137550 : Fin 149155) 266023
    Elkies28.K28Q014.datum289.translatedRoot Elkies28.K28Q014.datum290.translatedRoot Elkies28.K28Q014.datum291.translatedRoot
    Elkies28.K28Q014.datum289.exponent Elkies28.K28Q014.datum290.exponent Elkies28.K28Q014.datum291.exponent
    Elkies28.K28Q014.datum289.root Elkies28.K28Q014.datum290.root Elkies28.K28Q014.datum291.root
    23306 23307 23308
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum289 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum289 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23306, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum290 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum290 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum291 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum291 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23308, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137550) =
      [(23306, 2), (23307, 2), (23308, 2)])

/-- Fully split scalar CSR row 137551, above 266029. -/
theorem row_137551 : ordinaryPi (FullData.A.row (137551 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266029) := ⟨Elkies28.K28Q014.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137551 : Fin 149155) 266029
    Elkies28.K28Q014.datum293.translatedRoot Elkies28.K28Q014.datum294.translatedRoot Elkies28.K28Q014.datum295.translatedRoot
    Elkies28.K28Q014.datum293.exponent Elkies28.K28Q014.datum294.exponent Elkies28.K28Q014.datum295.exponent
    Elkies28.K28Q014.datum293.root Elkies28.K28Q014.datum294.root Elkies28.K28Q014.datum295.root
    23310 23311 23312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum293 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum293 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum294 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum294 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum294 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum295 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum295 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum295 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137551) =
      [(23310, 2), (23311, 2), (23312, 2)])

/-- Fully split scalar CSR row 137552, above 266093. -/
theorem row_137552 : ordinaryPi (FullData.A.row (137552 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266093) := ⟨Elkies28.K28Q014.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137552 : Fin 149155) 266093
    Elkies28.K28Q014.datum297.translatedRoot Elkies28.K28Q014.datum298.translatedRoot Elkies28.K28Q014.datum299.translatedRoot
    Elkies28.K28Q014.datum297.exponent Elkies28.K28Q014.datum298.exponent Elkies28.K28Q014.datum299.exponent
    Elkies28.K28Q014.datum297.root Elkies28.K28Q014.datum298.root Elkies28.K28Q014.datum299.root
    23314 23315 23316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum297 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum297 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum297 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum298 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum298 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum299 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum299 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137552) =
      [(23314, 2), (23315, 2), (23316, 2)])

/-- Fully split scalar CSR row 137553, above 266183. -/
theorem row_137553 : ordinaryPi (FullData.A.row (137553 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266183) := ⟨Elkies28.K28Q014.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137553 : Fin 149155) 266183
    Elkies28.K28Q014.datum304.translatedRoot Elkies28.K28Q014.datum305.translatedRoot Elkies28.K28Q014.datum306.translatedRoot
    Elkies28.K28Q014.datum304.exponent Elkies28.K28Q014.datum305.exponent Elkies28.K28Q014.datum306.exponent
    Elkies28.K28Q014.datum304.root Elkies28.K28Q014.datum305.root Elkies28.K28Q014.datum306.root
    23321 23322 23323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum304 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum304 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum305 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum305 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum306 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum306 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137553) =
      [(23321, 2), (23322, 2), (23323, 2)])

/-- Fully split scalar CSR row 137554, above 266269. -/
theorem row_137554 : ordinaryPi (FullData.A.row (137554 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266269) := ⟨Elkies28.K28Q014.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137554 : Fin 149155) 266269
    Elkies28.K28Q014.datum310.translatedRoot Elkies28.K28Q014.datum311.translatedRoot Elkies28.K28Q014.datum312.translatedRoot
    Elkies28.K28Q014.datum310.exponent Elkies28.K28Q014.datum311.exponent Elkies28.K28Q014.datum312.exponent
    Elkies28.K28Q014.datum310.root Elkies28.K28Q014.datum311.root Elkies28.K28Q014.datum312.root
    23327 23328 23329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum310 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum310 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum310 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum311 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum311 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum312 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum312 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137554) =
      [(23327, 2), (23328, 2), (23329, 2)])

/-- Fully split scalar CSR row 137555, above 266281. -/
theorem row_137555 : ordinaryPi (FullData.A.row (137555 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266281) := ⟨Elkies28.K28Q014.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137555 : Fin 149155) 266281
    Elkies28.K28Q014.datum313.translatedRoot Elkies28.K28Q014.datum314.translatedRoot Elkies28.K28Q014.datum315.translatedRoot
    Elkies28.K28Q014.datum313.exponent Elkies28.K28Q014.datum314.exponent Elkies28.K28Q014.datum315.exponent
    Elkies28.K28Q014.datum313.root Elkies28.K28Q014.datum314.root Elkies28.K28Q014.datum315.root
    23330 23331 23332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum313 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum313 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum313 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum314 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum314 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum315 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum315 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137555) =
      [(23330, 2), (23331, 2), (23332, 2)])

/-- Fully split scalar CSR row 137556, above 266369. -/
theorem row_137556 : ordinaryPi (FullData.A.row (137556 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266369) := ⟨Elkies28.K28Q014.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137556 : Fin 149155) 266369
    Elkies28.K28Q014.datum321.translatedRoot Elkies28.K28Q014.datum322.translatedRoot Elkies28.K28Q014.datum323.translatedRoot
    Elkies28.K28Q014.datum321.exponent Elkies28.K28Q014.datum322.exponent Elkies28.K28Q014.datum323.exponent
    Elkies28.K28Q014.datum321.root Elkies28.K28Q014.datum322.root Elkies28.K28Q014.datum323.root
    23338 23339 23340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum321 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum321 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum321 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum322 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum322 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum323 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum323 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137556) =
      [(23338, 2), (23339, 2), (23340, 2)])

/-- Fully split scalar CSR row 137557, above 266489. -/
theorem row_137557 : ordinaryPi (FullData.A.row (137557 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266489) := ⟨Elkies28.K28Q014.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137557 : Fin 149155) 266489
    Elkies28.K28Q014.datum328.translatedRoot Elkies28.K28Q014.datum329.translatedRoot Elkies28.K28Q014.datum330.translatedRoot
    Elkies28.K28Q014.datum328.exponent Elkies28.K28Q014.datum329.exponent Elkies28.K28Q014.datum330.exponent
    Elkies28.K28Q014.datum328.root Elkies28.K28Q014.datum329.root Elkies28.K28Q014.datum330.root
    23345 23346 23347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum328 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum328 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum329 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum329 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum330 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum330 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137557) =
      [(23345, 2), (23346, 2), (23347, 2)])

/-- Fully split scalar CSR row 137558, above 266677. -/
theorem row_137558 : ordinaryPi (FullData.A.row (137558 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266677) := ⟨Elkies28.K28Q014.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137558 : Fin 149155) 266677
    Elkies28.K28Q014.datum336.translatedRoot Elkies28.K28Q014.datum337.translatedRoot Elkies28.K28Q014.datum338.translatedRoot
    Elkies28.K28Q014.datum336.exponent Elkies28.K28Q014.datum337.exponent Elkies28.K28Q014.datum338.exponent
    Elkies28.K28Q014.datum336.root Elkies28.K28Q014.datum337.root Elkies28.K28Q014.datum338.root
    23353 23354 23355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum336 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum336 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum337 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum337 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum337 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum338 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum338 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum338 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137558) =
      [(23353, 2), (23354, 2), (23355, 2)])

/-- Fully split scalar CSR row 137559, above 266681. -/
theorem row_137559 : ordinaryPi (FullData.A.row (137559 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266681) := ⟨Elkies28.K28Q014.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137559 : Fin 149155) 266681
    Elkies28.K28Q014.datum339.translatedRoot Elkies28.K28Q014.datum340.translatedRoot Elkies28.K28Q014.datum341.translatedRoot
    Elkies28.K28Q014.datum339.exponent Elkies28.K28Q014.datum340.exponent Elkies28.K28Q014.datum341.exponent
    Elkies28.K28Q014.datum339.root Elkies28.K28Q014.datum340.root Elkies28.K28Q014.datum341.root
    23356 23357 23358
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum339 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum339 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23356, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum340 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum340 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum341 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum341 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23358, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137559) =
      [(23356, 2), (23357, 2), (23358, 2)])

/-- Fully split scalar CSR row 137560, above 266759. -/
theorem row_137560 : ordinaryPi (FullData.A.row (137560 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266759) := ⟨Elkies28.K28Q014.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137560 : Fin 149155) 266759
    Elkies28.K28Q014.datum344.translatedRoot Elkies28.K28Q014.datum345.translatedRoot Elkies28.K28Q014.datum346.translatedRoot
    Elkies28.K28Q014.datum344.exponent Elkies28.K28Q014.datum345.exponent Elkies28.K28Q014.datum346.exponent
    Elkies28.K28Q014.datum344.root Elkies28.K28Q014.datum345.root Elkies28.K28Q014.datum346.root
    23361 23362 23363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum344 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum344 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum345 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum345 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum346 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum346 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum346 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137560) =
      [(23361, 2), (23362, 2), (23363, 2)])

/-- Fully split scalar CSR row 137561, above 266797. -/
theorem row_137561 : ordinaryPi (FullData.A.row (137561 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266797) := ⟨Elkies28.K28Q014.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137561 : Fin 149155) 266797
    Elkies28.K28Q014.datum348.translatedRoot Elkies28.K28Q014.datum349.translatedRoot Elkies28.K28Q014.datum350.translatedRoot
    Elkies28.K28Q014.datum348.exponent Elkies28.K28Q014.datum349.exponent Elkies28.K28Q014.datum350.exponent
    Elkies28.K28Q014.datum348.root Elkies28.K28Q014.datum349.root Elkies28.K28Q014.datum350.root
    23365 23366 23367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum348 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum348 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum348 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum349 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum349 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum350 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum350 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137561) =
      [(23365, 2), (23366, 2), (23367, 2)])

/-- Fully split scalar CSR row 137562, above 266839. -/
theorem row_137562 : ordinaryPi (FullData.A.row (137562 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266839) := ⟨Elkies28.K28Q014.datum353.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137562 : Fin 149155) 266839
    Elkies28.K28Q014.datum353.translatedRoot Elkies28.K28Q014.datum354.translatedRoot Elkies28.K28Q014.datum355.translatedRoot
    Elkies28.K28Q014.datum353.exponent Elkies28.K28Q014.datum354.exponent Elkies28.K28Q014.datum355.exponent
    Elkies28.K28Q014.datum353.root Elkies28.K28Q014.datum354.root Elkies28.K28Q014.datum355.root
    23370 23371 23372
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum353 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum353 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum353 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum354 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum354 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum354 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23371, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum355 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum355 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum355 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23372, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137562) =
      [(23370, 2), (23371, 2), (23372, 2)])

/-- Fully split scalar CSR row 137563, above 266863. -/
theorem row_137563 : ordinaryPi (FullData.A.row (137563 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266863) := ⟨Elkies28.K28Q014.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137563 : Fin 149155) 266863
    Elkies28.K28Q014.datum356.translatedRoot Elkies28.K28Q014.datum357.translatedRoot Elkies28.K28Q014.datum358.translatedRoot
    Elkies28.K28Q014.datum356.exponent Elkies28.K28Q014.datum357.exponent Elkies28.K28Q014.datum358.exponent
    Elkies28.K28Q014.datum356.root Elkies28.K28Q014.datum357.root Elkies28.K28Q014.datum358.root
    23373 23374 23375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum356 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum356 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum356 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum357 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum357 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum357 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum358 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum358 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum358 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137563) =
      [(23373, 2), (23374, 2), (23375, 2)])

/-- Fully split scalar CSR row 137564, above 266897. -/
theorem row_137564 : ordinaryPi (FullData.A.row (137564 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266897) := ⟨Elkies28.K28Q014.datum360.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137564 : Fin 149155) 266897
    Elkies28.K28Q014.datum360.translatedRoot Elkies28.K28Q014.datum361.translatedRoot Elkies28.K28Q014.datum362.translatedRoot
    Elkies28.K28Q014.datum360.exponent Elkies28.K28Q014.datum361.exponent Elkies28.K28Q014.datum362.exponent
    Elkies28.K28Q014.datum360.root Elkies28.K28Q014.datum361.root Elkies28.K28Q014.datum362.root
    23377 23378 23379
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum360 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum360 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum360 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum361 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum361 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum361 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum362 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum362 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23379, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137564) =
      [(23377, 2), (23378, 2), (23379, 2)])

/-- Fully split scalar CSR row 137565, above 266947. -/
theorem row_137565 : ordinaryPi (FullData.A.row (137565 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 266947) := ⟨Elkies28.K28Q014.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137565 : Fin 149155) 266947
    Elkies28.K28Q014.datum366.translatedRoot Elkies28.K28Q014.datum367.translatedRoot Elkies28.K28Q014.datum368.translatedRoot
    Elkies28.K28Q014.datum366.exponent Elkies28.K28Q014.datum367.exponent Elkies28.K28Q014.datum368.exponent
    Elkies28.K28Q014.datum366.root Elkies28.K28Q014.datum367.root Elkies28.K28Q014.datum368.root
    23383 23384 23385
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum366 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum366 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum366 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23383, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum367 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum367 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum367 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum368 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum368 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23385, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137565) =
      [(23383, 2), (23384, 2), (23385, 2)])

/-- Fully split scalar CSR row 137566, above 267143. -/
theorem row_137566 : ordinaryPi (FullData.A.row (137566 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267143) := ⟨Elkies28.K28Q014.datum379.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137566 : Fin 149155) 267143
    Elkies28.K28Q014.datum379.translatedRoot Elkies28.K28Q014.datum380.translatedRoot Elkies28.K28Q014.datum381.translatedRoot
    Elkies28.K28Q014.datum379.exponent Elkies28.K28Q014.datum380.exponent Elkies28.K28Q014.datum381.exponent
    Elkies28.K28Q014.datum379.root Elkies28.K28Q014.datum380.root Elkies28.K28Q014.datum381.root
    23396 23397 23398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum379 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum379 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum380 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum380 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum381 ∈ Elkies28.K28C116.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum381 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137566) =
      [(23396, 2), (23397, 2), (23398, 2)])

/-- Fully split scalar CSR row 137567, above 267299. -/
theorem row_137567 : ordinaryPi (FullData.A.row (137567 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267299) := ⟨Elkies28.K28Q014.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137567 : Fin 149155) 267299
    Elkies28.K28Q014.datum389.translatedRoot Elkies28.K28Q014.datum390.translatedRoot Elkies28.K28Q014.datum391.translatedRoot
    Elkies28.K28Q014.datum389.exponent Elkies28.K28Q014.datum390.exponent Elkies28.K28Q014.datum391.exponent
    Elkies28.K28Q014.datum389.root Elkies28.K28Q014.datum390.root Elkies28.K28Q014.datum391.root
    23406 23407 23408
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum389 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum389 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23406, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum390 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum390 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum390 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23407, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum391 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum391 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum391 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23408, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137567) =
      [(23406, 2), (23407, 2), (23408, 2)])

/-- Fully split scalar CSR row 137568, above 267341. -/
theorem row_137568 : ordinaryPi (FullData.A.row (137568 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267341) := ⟨Elkies28.K28Q014.datum394.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137568 : Fin 149155) 267341
    Elkies28.K28Q014.datum394.translatedRoot Elkies28.K28Q014.datum395.translatedRoot Elkies28.K28Q014.datum396.translatedRoot
    Elkies28.K28Q014.datum394.exponent Elkies28.K28Q014.datum395.exponent Elkies28.K28Q014.datum396.exponent
    Elkies28.K28Q014.datum394.root Elkies28.K28Q014.datum395.root Elkies28.K28Q014.datum396.root
    23411 23412 23413
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum394 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum394 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum394 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23411, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum395 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum395 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum395 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23412, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum396 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum396 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum396 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q014.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23413, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137568) =
      [(23411, 2), (23412, 2), (23413, 2)])

/-- Fully split scalar CSR row 137569, above 267413. -/
theorem row_137569 : ordinaryPi (FullData.A.row (137569 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267413) := ⟨Elkies28.K28Q015.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137569 : Fin 149155) 267413
    Elkies28.K28Q015.datum001.translatedRoot Elkies28.K28Q015.datum002.translatedRoot Elkies28.K28Q015.datum003.translatedRoot
    Elkies28.K28Q015.datum001.exponent Elkies28.K28Q015.datum002.exponent Elkies28.K28Q015.datum003.exponent
    Elkies28.K28Q015.datum001.root Elkies28.K28Q015.datum002.root Elkies28.K28Q015.datum003.root
    23418 23419 23420
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum001 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum001 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23418, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum002 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum002 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum003 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum003 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23420, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137569) =
      [(23418, 2), (23419, 2), (23420, 2)])

/-- Fully split scalar CSR row 137570, above 267431. -/
theorem row_137570 : ordinaryPi (FullData.A.row (137570 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267431) := ⟨Elkies28.K28Q015.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137570 : Fin 149155) 267431
    Elkies28.K28Q015.datum005.translatedRoot Elkies28.K28Q015.datum006.translatedRoot Elkies28.K28Q015.datum007.translatedRoot
    Elkies28.K28Q015.datum005.exponent Elkies28.K28Q015.datum006.exponent Elkies28.K28Q015.datum007.exponent
    Elkies28.K28Q015.datum005.root Elkies28.K28Q015.datum006.root Elkies28.K28Q015.datum007.root
    23422 23423 23424
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum005 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum005 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum006 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum006 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23423, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum007 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum007 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23424, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137570) =
      [(23422, 2), (23423, 2), (23424, 2)])

/-- Fully split scalar CSR row 137571, above 267469. -/
theorem row_137571 : ordinaryPi (FullData.A.row (137571 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267469) := ⟨Elkies28.K28Q015.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137571 : Fin 149155) 267469
    Elkies28.K28Q015.datum009.translatedRoot Elkies28.K28Q015.datum010.translatedRoot Elkies28.K28Q015.datum011.translatedRoot
    Elkies28.K28Q015.datum009.exponent Elkies28.K28Q015.datum010.exponent Elkies28.K28Q015.datum011.exponent
    Elkies28.K28Q015.datum009.root Elkies28.K28Q015.datum010.root Elkies28.K28Q015.datum011.root
    23426 23427 23428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum009 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum009 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum010 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum010 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum011 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum011 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137571) =
      [(23426, 2), (23427, 2), (23428, 2)])

/-- Fully split scalar CSR row 137572, above 267481. -/
theorem row_137572 : ordinaryPi (FullData.A.row (137572 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267481) := ⟨Elkies28.K28Q015.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137572 : Fin 149155) 267481
    Elkies28.K28Q015.datum013.translatedRoot Elkies28.K28Q015.datum014.translatedRoot Elkies28.K28Q015.datum015.translatedRoot
    Elkies28.K28Q015.datum013.exponent Elkies28.K28Q015.datum014.exponent Elkies28.K28Q015.datum015.exponent
    Elkies28.K28Q015.datum013.root Elkies28.K28Q015.datum014.root Elkies28.K28Q015.datum015.root
    23430 23431 23432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum013 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum013 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum014 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum014 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum015 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum015 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137572) =
      [(23430, 2), (23431, 2), (23432, 2)])

/-- Fully split scalar CSR row 137573, above 267521. -/
theorem row_137573 : ordinaryPi (FullData.A.row (137573 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267521) := ⟨Elkies28.K28Q015.datum018.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137573 : Fin 149155) 267521
    Elkies28.K28Q015.datum018.translatedRoot Elkies28.K28Q015.datum019.translatedRoot Elkies28.K28Q015.datum020.translatedRoot
    Elkies28.K28Q015.datum018.exponent Elkies28.K28Q015.datum019.exponent Elkies28.K28Q015.datum020.exponent
    Elkies28.K28Q015.datum018.root Elkies28.K28Q015.datum019.root Elkies28.K28Q015.datum020.root
    23435 23436 23437
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum018 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum018 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23435, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum019 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum019 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum020 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum020 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23437, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137573) =
      [(23435, 2), (23436, 2), (23437, 2)])

/-- Fully split scalar CSR row 137574, above 267581. -/
theorem row_137574 : ordinaryPi (FullData.A.row (137574 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267581) := ⟨Elkies28.K28Q015.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137574 : Fin 149155) 267581
    Elkies28.K28Q015.datum023.translatedRoot Elkies28.K28Q015.datum024.translatedRoot Elkies28.K28Q015.datum025.translatedRoot
    Elkies28.K28Q015.datum023.exponent Elkies28.K28Q015.datum024.exponent Elkies28.K28Q015.datum025.exponent
    Elkies28.K28Q015.datum023.root Elkies28.K28Q015.datum024.root Elkies28.K28Q015.datum025.root
    23440 23441 23442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum023 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum023 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum023 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum024 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum024 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum025 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum025 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137574) =
      [(23440, 2), (23441, 2), (23442, 2)])

/-- Fully split scalar CSR row 137575, above 267587. -/
theorem row_137575 : ordinaryPi (FullData.A.row (137575 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267587) := ⟨Elkies28.K28Q015.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137575 : Fin 149155) 267587
    Elkies28.K28Q015.datum026.translatedRoot Elkies28.K28Q015.datum027.translatedRoot Elkies28.K28Q015.datum028.translatedRoot
    Elkies28.K28Q015.datum026.exponent Elkies28.K28Q015.datum027.exponent Elkies28.K28Q015.datum028.exponent
    Elkies28.K28Q015.datum026.root Elkies28.K28Q015.datum027.root Elkies28.K28Q015.datum028.root
    23443 23444 23445
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum026 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum026 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum027 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum027 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23444, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum028 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum028 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23445, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137575) =
      [(23443, 2), (23444, 2), (23445, 2)])

/-- Fully split scalar CSR row 137576, above 267613. -/
theorem row_137576 : ordinaryPi (FullData.A.row (137576 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267613) := ⟨Elkies28.K28Q015.datum031.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137576 : Fin 149155) 267613
    Elkies28.K28Q015.datum031.translatedRoot Elkies28.K28Q015.datum032.translatedRoot Elkies28.K28Q015.datum033.translatedRoot
    Elkies28.K28Q015.datum031.exponent Elkies28.K28Q015.datum032.exponent Elkies28.K28Q015.datum033.exponent
    Elkies28.K28Q015.datum031.root Elkies28.K28Q015.datum032.root Elkies28.K28Q015.datum033.root
    23448 23449 23450
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum031 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum031 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23448, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum032 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum032 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum033 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum033 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23450, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137576) =
      [(23448, 2), (23449, 2), (23450, 2)])

/-- Fully split scalar CSR row 137577, above 267667. -/
theorem row_137577 : ordinaryPi (FullData.A.row (137577 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267667) := ⟨Elkies28.K28Q015.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137577 : Fin 149155) 267667
    Elkies28.K28Q015.datum038.translatedRoot Elkies28.K28Q015.datum039.translatedRoot Elkies28.K28Q015.datum040.translatedRoot
    Elkies28.K28Q015.datum038.exponent Elkies28.K28Q015.datum039.exponent Elkies28.K28Q015.datum040.exponent
    Elkies28.K28Q015.datum038.root Elkies28.K28Q015.datum039.root Elkies28.K28Q015.datum040.root
    23455 23456 23457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum038 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum038 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum038 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum039 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum039 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum040 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum040 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137577) =
      [(23455, 2), (23456, 2), (23457, 2)])

/-- Fully split scalar CSR row 137578, above 267679. -/
theorem row_137578 : ordinaryPi (FullData.A.row (137578 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267679) := ⟨Elkies28.K28Q015.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137578 : Fin 149155) 267679
    Elkies28.K28Q015.datum042.translatedRoot Elkies28.K28Q015.datum043.translatedRoot Elkies28.K28Q015.datum044.translatedRoot
    Elkies28.K28Q015.datum042.exponent Elkies28.K28Q015.datum043.exponent Elkies28.K28Q015.datum044.exponent
    Elkies28.K28Q015.datum042.root Elkies28.K28Q015.datum043.root Elkies28.K28Q015.datum044.root
    23459 23460 23461
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum042 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum042 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23459, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum043 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum043 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum044 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum044 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23461, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137578) =
      [(23459, 2), (23460, 2), (23461, 2)])

/-- Fully split scalar CSR row 137579, above 267781. -/
theorem row_137579 : ordinaryPi (FullData.A.row (137579 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267781) := ⟨Elkies28.K28Q015.datum049.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137579 : Fin 149155) 267781
    Elkies28.K28Q015.datum049.translatedRoot Elkies28.K28Q015.datum050.translatedRoot Elkies28.K28Q015.datum051.translatedRoot
    Elkies28.K28Q015.datum049.exponent Elkies28.K28Q015.datum050.exponent Elkies28.K28Q015.datum051.exponent
    Elkies28.K28Q015.datum049.root Elkies28.K28Q015.datum050.root Elkies28.K28Q015.datum051.root
    23466 23467 23468
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum049 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum049 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23466, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum050 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum050 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23467, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum051 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum051 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum051 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23468, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137579) =
      [(23466, 2), (23467, 2), (23468, 2)])

/-- Fully split scalar CSR row 137580, above 267829. -/
theorem row_137580 : ordinaryPi (FullData.A.row (137580 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267829) := ⟨Elkies28.K28Q015.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137580 : Fin 149155) 267829
    Elkies28.K28Q015.datum054.translatedRoot Elkies28.K28Q015.datum055.translatedRoot Elkies28.K28Q015.datum056.translatedRoot
    Elkies28.K28Q015.datum054.exponent Elkies28.K28Q015.datum055.exponent Elkies28.K28Q015.datum056.exponent
    Elkies28.K28Q015.datum054.root Elkies28.K28Q015.datum055.root Elkies28.K28Q015.datum056.root
    23471 23472 23473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum054 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum054 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum055 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum055 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum056 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum056 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137580) =
      [(23471, 2), (23472, 2), (23473, 2)])

/-- Fully split scalar CSR row 137581, above 267887. -/
theorem row_137581 : ordinaryPi (FullData.A.row (137581 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267887) := ⟨Elkies28.K28Q015.datum060.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137581 : Fin 149155) 267887
    Elkies28.K28Q015.datum060.translatedRoot Elkies28.K28Q015.datum061.translatedRoot Elkies28.K28Q015.datum062.translatedRoot
    Elkies28.K28Q015.datum060.exponent Elkies28.K28Q015.datum061.exponent Elkies28.K28Q015.datum062.exponent
    Elkies28.K28Q015.datum060.root Elkies28.K28Q015.datum061.root Elkies28.K28Q015.datum062.root
    23477 23478 23479
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum060 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum060 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum060 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum060 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum060 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23477, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum061 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum061 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum062 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum062 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23479, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137581) =
      [(23477, 2), (23478, 2), (23479, 2)])

/-- Fully split scalar CSR row 137582, above 267899. -/
theorem row_137582 : ordinaryPi (FullData.A.row (137582 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267899) := ⟨Elkies28.K28Q015.datum064.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137582 : Fin 149155) 267899
    Elkies28.K28Q015.datum064.translatedRoot Elkies28.K28Q015.datum065.translatedRoot Elkies28.K28Q015.datum066.translatedRoot
    Elkies28.K28Q015.datum064.exponent Elkies28.K28Q015.datum065.exponent Elkies28.K28Q015.datum066.exponent
    Elkies28.K28Q015.datum064.root Elkies28.K28Q015.datum065.root Elkies28.K28Q015.datum066.root
    23481 23482 23483
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum064 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum064 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum064 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum064 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum064 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23481, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum065 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum065 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23482, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum066 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum066 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23483, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137582) =
      [(23481, 2), (23482, 2), (23483, 2)])

/-- Fully split scalar CSR row 137583, above 267959. -/
theorem row_137583 : ordinaryPi (FullData.A.row (137583 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 267959) := ⟨Elkies28.K28Q015.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137583 : Fin 149155) 267959
    Elkies28.K28Q015.datum070.translatedRoot Elkies28.K28Q015.datum071.translatedRoot Elkies28.K28Q015.datum072.translatedRoot
    Elkies28.K28Q015.datum070.exponent Elkies28.K28Q015.datum071.exponent Elkies28.K28Q015.datum072.exponent
    Elkies28.K28Q015.datum070.root Elkies28.K28Q015.datum071.root Elkies28.K28Q015.datum072.root
    23487 23488 23489
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum070 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum070 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23487, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum071 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum071 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum071 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23488, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum072 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum072 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23489, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137583) =
      [(23487, 2), (23488, 2), (23489, 2)])

/-- Fully split scalar CSR row 137584, above 268487. -/
theorem row_137584 : ordinaryPi (FullData.A.row (137584 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 268487) := ⟨Elkies28.K28Q015.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137584 : Fin 149155) 268487
    Elkies28.K28Q015.datum093.translatedRoot Elkies28.K28Q015.datum094.translatedRoot Elkies28.K28Q015.datum095.translatedRoot
    Elkies28.K28Q015.datum093.exponent Elkies28.K28Q015.datum094.exponent Elkies28.K28Q015.datum095.exponent
    Elkies28.K28Q015.datum093.root Elkies28.K28Q015.datum094.root Elkies28.K28Q015.datum095.root
    23510 23511 23512
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum093 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum093 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23510, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum094 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum094 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum095 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum095 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23512, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137584) =
      [(23510, 2), (23511, 2), (23512, 2)])

/-- Fully split scalar CSR row 137585, above 268643. -/
theorem row_137585 : ordinaryPi (FullData.A.row (137585 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 268643) := ⟨Elkies28.K28Q015.datum105.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137585 : Fin 149155) 268643
    Elkies28.K28Q015.datum105.translatedRoot Elkies28.K28Q015.datum106.translatedRoot Elkies28.K28Q015.datum107.translatedRoot
    Elkies28.K28Q015.datum105.exponent Elkies28.K28Q015.datum106.exponent Elkies28.K28Q015.datum107.exponent
    Elkies28.K28Q015.datum105.root Elkies28.K28Q015.datum106.root Elkies28.K28Q015.datum107.root
    23522 23523 23524
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum105 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum105 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23522, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum106 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum106 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum107 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum107 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23524, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137585) =
      [(23522, 2), (23523, 2), (23524, 2)])

/-- Fully split scalar CSR row 137586, above 268693. -/
theorem row_137586 : ordinaryPi (FullData.A.row (137586 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 268693) := ⟨Elkies28.K28Q015.datum109.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137586 : Fin 149155) 268693
    Elkies28.K28Q015.datum109.translatedRoot Elkies28.K28Q015.datum110.translatedRoot Elkies28.K28Q015.datum111.translatedRoot
    Elkies28.K28Q015.datum109.exponent Elkies28.K28Q015.datum110.exponent Elkies28.K28Q015.datum111.exponent
    Elkies28.K28Q015.datum109.root Elkies28.K28Q015.datum110.root Elkies28.K28Q015.datum111.root
    23526 23527 23528
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum109 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum109 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum110 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum110 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23527, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum111 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum111 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23528, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137586) =
      [(23526, 2), (23527, 2), (23528, 2)])

/-- Fully split scalar CSR row 137587, above 268733. -/
theorem row_137587 : ordinaryPi (FullData.A.row (137587 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 268733) := ⟨Elkies28.K28Q015.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137587 : Fin 149155) 268733
    Elkies28.K28Q015.datum113.translatedRoot Elkies28.K28Q015.datum114.translatedRoot Elkies28.K28Q015.datum115.translatedRoot
    Elkies28.K28Q015.datum113.exponent Elkies28.K28Q015.datum114.exponent Elkies28.K28Q015.datum115.exponent
    Elkies28.K28Q015.datum113.root Elkies28.K28Q015.datum114.root Elkies28.K28Q015.datum115.root
    23530 23531 23532
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum113 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum113 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23530, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum114 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum114 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum115 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum115 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23532, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137587) =
      [(23530, 2), (23531, 2), (23532, 2)])

/-- Fully split scalar CSR row 137588, above 268747. -/
theorem row_137588 : ordinaryPi (FullData.A.row (137588 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 268747) := ⟨Elkies28.K28Q015.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137588 : Fin 149155) 268747
    Elkies28.K28Q015.datum116.translatedRoot Elkies28.K28Q015.datum117.translatedRoot Elkies28.K28Q015.datum118.translatedRoot
    Elkies28.K28Q015.datum116.exponent Elkies28.K28Q015.datum117.exponent Elkies28.K28Q015.datum118.exponent
    Elkies28.K28Q015.datum116.root Elkies28.K28Q015.datum117.root Elkies28.K28Q015.datum118.root
    23533 23534 23535
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum116 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum116 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23533, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum117 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum117 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23534, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum118 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum118 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23535, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137588) =
      [(23533, 2), (23534, 2), (23535, 2)])

/-- Fully split scalar CSR row 137589, above 268789. -/
theorem row_137589 : ordinaryPi (FullData.A.row (137589 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 268789) := ⟨Elkies28.K28Q015.datum125.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137589 : Fin 149155) 268789
    Elkies28.K28Q015.datum125.translatedRoot Elkies28.K28Q015.datum126.translatedRoot Elkies28.K28Q015.datum127.translatedRoot
    Elkies28.K28Q015.datum125.exponent Elkies28.K28Q015.datum126.exponent Elkies28.K28Q015.datum127.exponent
    Elkies28.K28Q015.datum125.root Elkies28.K28Q015.datum126.root Elkies28.K28Q015.datum127.root
    23542 23543 23544
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum125 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum125 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum126 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum126 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23543, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum127 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum127 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum127 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23544, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137589) =
      [(23542, 2), (23543, 2), (23544, 2)])

/-- Fully split scalar CSR row 137590, above 268883. -/
theorem row_137590 : ordinaryPi (FullData.A.row (137590 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 268883) := ⟨Elkies28.K28Q015.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137590 : Fin 149155) 268883
    Elkies28.K28Q015.datum134.translatedRoot Elkies28.K28Q015.datum135.translatedRoot Elkies28.K28Q015.datum136.translatedRoot
    Elkies28.K28Q015.datum134.exponent Elkies28.K28Q015.datum135.exponent Elkies28.K28Q015.datum136.exponent
    Elkies28.K28Q015.datum134.root Elkies28.K28Q015.datum135.root Elkies28.K28Q015.datum136.root
    23551 23552 23553
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum134 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum134 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23551, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum135 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum135 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum136 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum136 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23553, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137590) =
      [(23551, 2), (23552, 2), (23553, 2)])

/-- Fully split scalar CSR row 137591, above 268997. -/
theorem row_137591 : ordinaryPi (FullData.A.row (137591 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 268997) := ⟨Elkies28.K28Q015.datum144.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137591 : Fin 149155) 268997
    Elkies28.K28Q015.datum144.translatedRoot Elkies28.K28Q015.datum145.translatedRoot Elkies28.K28Q015.datum146.translatedRoot
    Elkies28.K28Q015.datum144.exponent Elkies28.K28Q015.datum145.exponent Elkies28.K28Q015.datum146.exponent
    Elkies28.K28Q015.datum144.root Elkies28.K28Q015.datum145.root Elkies28.K28Q015.datum146.root
    23561 23562 23563
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum144 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum144 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum144 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23561, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum145 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum145 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum145 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum146 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum146 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23563, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137591) =
      [(23561, 2), (23562, 2), (23563, 2)])

/-- Fully split scalar CSR row 137592, above 269063. -/
theorem row_137592 : ordinaryPi (FullData.A.row (137592 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269063) := ⟨Elkies28.K28Q015.datum150.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137592 : Fin 149155) 269063
    Elkies28.K28Q015.datum150.translatedRoot Elkies28.K28Q015.datum151.translatedRoot Elkies28.K28Q015.datum152.translatedRoot
    Elkies28.K28Q015.datum150.exponent Elkies28.K28Q015.datum151.exponent Elkies28.K28Q015.datum152.exponent
    Elkies28.K28Q015.datum150.root Elkies28.K28Q015.datum151.root Elkies28.K28Q015.datum152.root
    23567 23568 23569
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum150 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum150 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum151 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum151 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum151 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23568, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum152 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum152 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23569, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137592) =
      [(23567, 2), (23568, 2), (23569, 2)])

/-- Fully split scalar CSR row 137593, above 269069. -/
theorem row_137593 : ordinaryPi (FullData.A.row (137593 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269069) := ⟨Elkies28.K28Q015.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137593 : Fin 149155) 269069
    Elkies28.K28Q015.datum153.translatedRoot Elkies28.K28Q015.datum154.translatedRoot Elkies28.K28Q015.datum155.translatedRoot
    Elkies28.K28Q015.datum153.exponent Elkies28.K28Q015.datum154.exponent Elkies28.K28Q015.datum155.exponent
    Elkies28.K28Q015.datum153.root Elkies28.K28Q015.datum154.root Elkies28.K28Q015.datum155.root
    23570 23571 23572
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum153 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum153 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum154 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum154 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23571, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum155 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum155 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23572, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137593) =
      [(23570, 2), (23571, 2), (23572, 2)])

/-- Fully split scalar CSR row 137594, above 269141. -/
theorem row_137594 : ordinaryPi (FullData.A.row (137594 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269141) := ⟨Elkies28.K28Q015.datum158.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137594 : Fin 149155) 269141
    Elkies28.K28Q015.datum158.translatedRoot Elkies28.K28Q015.datum159.translatedRoot Elkies28.K28Q015.datum160.translatedRoot
    Elkies28.K28Q015.datum158.exponent Elkies28.K28Q015.datum159.exponent Elkies28.K28Q015.datum160.exponent
    Elkies28.K28Q015.datum158.root Elkies28.K28Q015.datum159.root Elkies28.K28Q015.datum160.root
    23575 23576 23577
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum158 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum158 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23575, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum159 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum159 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23576, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum160 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum160 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23577, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137594) =
      [(23575, 2), (23576, 2), (23577, 2)])

/-- Fully split scalar CSR row 137595, above 269177. -/
theorem row_137595 : ordinaryPi (FullData.A.row (137595 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269177) := ⟨Elkies28.K28Q015.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137595 : Fin 149155) 269177
    Elkies28.K28Q015.datum161.translatedRoot Elkies28.K28Q015.datum162.translatedRoot Elkies28.K28Q015.datum163.translatedRoot
    Elkies28.K28Q015.datum161.exponent Elkies28.K28Q015.datum162.exponent Elkies28.K28Q015.datum163.exponent
    Elkies28.K28Q015.datum161.root Elkies28.K28Q015.datum162.root Elkies28.K28Q015.datum163.root
    23578 23579 23580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum161 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum161 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum162 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum162 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum163 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum163 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137595) =
      [(23578, 2), (23579, 2), (23580, 2)])

/-- Fully split scalar CSR row 137596, above 269179. -/
theorem row_137596 : ordinaryPi (FullData.A.row (137596 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269179) := ⟨Elkies28.K28Q015.datum164.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137596 : Fin 149155) 269179
    Elkies28.K28Q015.datum164.translatedRoot Elkies28.K28Q015.datum165.translatedRoot Elkies28.K28Q015.datum166.translatedRoot
    Elkies28.K28Q015.datum164.exponent Elkies28.K28Q015.datum165.exponent Elkies28.K28Q015.datum166.exponent
    Elkies28.K28Q015.datum164.root Elkies28.K28Q015.datum165.root Elkies28.K28Q015.datum166.root
    23581 23582 23583
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum164 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum164 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum165 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum165 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23582, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum166 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum166 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum166 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23583, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137596) =
      [(23581, 2), (23582, 2), (23583, 2)])

/-- Fully split scalar CSR row 137597, above 269189. -/
theorem row_137597 : ordinaryPi (FullData.A.row (137597 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269189) := ⟨Elkies28.K28Q015.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137597 : Fin 149155) 269189
    Elkies28.K28Q015.datum168.translatedRoot Elkies28.K28Q015.datum169.translatedRoot Elkies28.K28Q015.datum170.translatedRoot
    Elkies28.K28Q015.datum168.exponent Elkies28.K28Q015.datum169.exponent Elkies28.K28Q015.datum170.exponent
    Elkies28.K28Q015.datum168.root Elkies28.K28Q015.datum169.root Elkies28.K28Q015.datum170.root
    23585 23586 23587
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum168 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum168 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23585, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum169 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum169 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23586, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum170 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum170 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23587, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137597) =
      [(23585, 2), (23586, 2), (23587, 2)])

/-- Fully split scalar CSR row 137598, above 269209. -/
theorem row_137598 : ordinaryPi (FullData.A.row (137598 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269209) := ⟨Elkies28.K28Q015.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137598 : Fin 149155) 269209
    Elkies28.K28Q015.datum172.translatedRoot Elkies28.K28Q015.datum173.translatedRoot Elkies28.K28Q015.datum174.translatedRoot
    Elkies28.K28Q015.datum172.exponent Elkies28.K28Q015.datum173.exponent Elkies28.K28Q015.datum174.exponent
    Elkies28.K28Q015.datum172.root Elkies28.K28Q015.datum173.root Elkies28.K28Q015.datum174.root
    23589 23590 23591
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum172 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum172 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23589, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum173 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum173 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum174 ∈ Elkies28.K28C117.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum174 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23591, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137598) =
      [(23589, 2), (23590, 2), (23591, 2)])

/-- Fully split scalar CSR row 137599, above 269327. -/
theorem row_137599 : ordinaryPi (FullData.A.row (137599 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269327) := ⟨Elkies28.K28Q015.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137599 : Fin 149155) 269327
    Elkies28.K28Q015.datum183.translatedRoot Elkies28.K28Q015.datum184.translatedRoot Elkies28.K28Q015.datum185.translatedRoot
    Elkies28.K28Q015.datum183.exponent Elkies28.K28Q015.datum184.exponent Elkies28.K28Q015.datum185.exponent
    Elkies28.K28Q015.datum183.root Elkies28.K28Q015.datum184.root Elkies28.K28Q015.datum185.root
    23600 23601 23602
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum183 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum183 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum184 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum184 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum185 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum185 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23602, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137599) =
      [(23600, 2), (23601, 2), (23602, 2)])

/-- Fully split scalar CSR row 137600, above 269387. -/
theorem row_137600 : ordinaryPi (FullData.A.row (137600 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269387) := ⟨Elkies28.K28Q015.datum188.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137600 : Fin 149155) 269387
    Elkies28.K28Q015.datum188.translatedRoot Elkies28.K28Q015.datum189.translatedRoot Elkies28.K28Q015.datum190.translatedRoot
    Elkies28.K28Q015.datum188.exponent Elkies28.K28Q015.datum189.exponent Elkies28.K28Q015.datum190.exponent
    Elkies28.K28Q015.datum188.root Elkies28.K28Q015.datum189.root Elkies28.K28Q015.datum190.root
    23605 23606 23607
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum188 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum188 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum189 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum189 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum189 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23606, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum190 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum190 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum190 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23607, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137600) =
      [(23605, 2), (23606, 2), (23607, 2)])

/-- Fully split scalar CSR row 137601, above 269393. -/
theorem row_137601 : ordinaryPi (FullData.A.row (137601 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269393) := ⟨Elkies28.K28Q015.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137601 : Fin 149155) 269393
    Elkies28.K28Q015.datum192.translatedRoot Elkies28.K28Q015.datum193.translatedRoot Elkies28.K28Q015.datum194.translatedRoot
    Elkies28.K28Q015.datum192.exponent Elkies28.K28Q015.datum193.exponent Elkies28.K28Q015.datum194.exponent
    Elkies28.K28Q015.datum192.root Elkies28.K28Q015.datum193.root Elkies28.K28Q015.datum194.root
    23609 23610 23611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum192 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum192 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum192 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum193 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum193 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum194 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum194 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137601) =
      [(23609, 2), (23610, 2), (23611, 2)])

/-- Fully split scalar CSR row 137602, above 269513. -/
theorem row_137602 : ordinaryPi (FullData.A.row (137602 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269513) := ⟨Elkies28.K28Q015.datum198.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137602 : Fin 149155) 269513
    Elkies28.K28Q015.datum198.translatedRoot Elkies28.K28Q015.datum199.translatedRoot Elkies28.K28Q015.datum200.translatedRoot
    Elkies28.K28Q015.datum198.exponent Elkies28.K28Q015.datum199.exponent Elkies28.K28Q015.datum200.exponent
    Elkies28.K28Q015.datum198.root Elkies28.K28Q015.datum199.root Elkies28.K28Q015.datum200.root
    23615 23616 23617
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum198 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum198 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23615, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum199 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum199 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23616, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum200 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum200 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum200 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23617, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137602) =
      [(23615, 2), (23616, 2), (23617, 2)])

/-- Fully split scalar CSR row 137603, above 269519. -/
theorem row_137603 : ordinaryPi (FullData.A.row (137603 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269519) := ⟨Elkies28.K28Q015.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137603 : Fin 149155) 269519
    Elkies28.K28Q015.datum201.translatedRoot Elkies28.K28Q015.datum202.translatedRoot Elkies28.K28Q015.datum203.translatedRoot
    Elkies28.K28Q015.datum201.exponent Elkies28.K28Q015.datum202.exponent Elkies28.K28Q015.datum203.exponent
    Elkies28.K28Q015.datum201.root Elkies28.K28Q015.datum202.root Elkies28.K28Q015.datum203.root
    23618 23619 23620
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum201 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum201 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum201 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum202 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum202 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum202 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23619, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum203 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum203 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum203 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23620, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137603) =
      [(23618, 2), (23619, 2), (23620, 2)])

/-- Fully split scalar CSR row 137604, above 269527. -/
theorem row_137604 : ordinaryPi (FullData.A.row (137604 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269527) := ⟨Elkies28.K28Q015.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137604 : Fin 149155) 269527
    Elkies28.K28Q015.datum204.translatedRoot Elkies28.K28Q015.datum205.translatedRoot Elkies28.K28Q015.datum206.translatedRoot
    Elkies28.K28Q015.datum204.exponent Elkies28.K28Q015.datum205.exponent Elkies28.K28Q015.datum206.exponent
    Elkies28.K28Q015.datum204.root Elkies28.K28Q015.datum205.root Elkies28.K28Q015.datum206.root
    23621 23622 23623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum204 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum204 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum204 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum205 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum205 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum205 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum206 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum206 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum206 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137604) =
      [(23621, 2), (23622, 2), (23623, 2)])

/-- Fully split scalar CSR row 137605, above 269561. -/
theorem row_137605 : ordinaryPi (FullData.A.row (137605 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269561) := ⟨Elkies28.K28Q015.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137605 : Fin 149155) 269561
    Elkies28.K28Q015.datum208.translatedRoot Elkies28.K28Q015.datum209.translatedRoot Elkies28.K28Q015.datum210.translatedRoot
    Elkies28.K28Q015.datum208.exponent Elkies28.K28Q015.datum209.exponent Elkies28.K28Q015.datum210.exponent
    Elkies28.K28Q015.datum208.root Elkies28.K28Q015.datum209.root Elkies28.K28Q015.datum210.root
    23625 23626 23627
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum208 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum208 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum208 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23625, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum209 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum209 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum209 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23626, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum210 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum210 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum210 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23627, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137605) =
      [(23625, 2), (23626, 2), (23627, 2)])

/-- Fully split scalar CSR row 137606, above 269617. -/
theorem row_137606 : ordinaryPi (FullData.A.row (137606 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269617) := ⟨Elkies28.K28Q015.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137606 : Fin 149155) 269617
    Elkies28.K28Q015.datum213.translatedRoot Elkies28.K28Q015.datum214.translatedRoot Elkies28.K28Q015.datum215.translatedRoot
    Elkies28.K28Q015.datum213.exponent Elkies28.K28Q015.datum214.exponent Elkies28.K28Q015.datum215.exponent
    Elkies28.K28Q015.datum213.root Elkies28.K28Q015.datum214.root Elkies28.K28Q015.datum215.root
    23630 23631 23632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum213 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum213 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum213 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum214 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum214 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum214 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum215 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum215 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum215 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137606) =
      [(23630, 2), (23631, 2), (23632, 2)])

/-- Fully split scalar CSR row 137607, above 269701. -/
theorem row_137607 : ordinaryPi (FullData.A.row (137607 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269701) := ⟨Elkies28.K28Q015.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137607 : Fin 149155) 269701
    Elkies28.K28Q015.datum217.translatedRoot Elkies28.K28Q015.datum218.translatedRoot Elkies28.K28Q015.datum219.translatedRoot
    Elkies28.K28Q015.datum217.exponent Elkies28.K28Q015.datum218.exponent Elkies28.K28Q015.datum219.exponent
    Elkies28.K28Q015.datum217.root Elkies28.K28Q015.datum218.root Elkies28.K28Q015.datum219.root
    23634 23635 23636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum217 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum217 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum217 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum218 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum218 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum218 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum219 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum219 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum219 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137607) =
      [(23634, 2), (23635, 2), (23636, 2)])

/-- Fully split scalar CSR row 137608, above 269947. -/
theorem row_137608 : ordinaryPi (FullData.A.row (137608 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269947) := ⟨Elkies28.K28Q015.datum231.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137608 : Fin 149155) 269947
    Elkies28.K28Q015.datum231.translatedRoot Elkies28.K28Q015.datum232.translatedRoot Elkies28.K28Q015.datum233.translatedRoot
    Elkies28.K28Q015.datum231.exponent Elkies28.K28Q015.datum232.exponent Elkies28.K28Q015.datum233.exponent
    Elkies28.K28Q015.datum231.root Elkies28.K28Q015.datum232.root Elkies28.K28Q015.datum233.root
    23648 23649 23650
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum231 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum231 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum231 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23648, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum232 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum232 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum232 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23649, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum233 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum233 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum233 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23650, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137608) =
      [(23648, 2), (23649, 2), (23650, 2)])

/-- Fully split scalar CSR row 137609, above 269953. -/
theorem row_137609 : ordinaryPi (FullData.A.row (137609 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 269953) := ⟨Elkies28.K28Q015.datum234.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137609 : Fin 149155) 269953
    Elkies28.K28Q015.datum234.translatedRoot Elkies28.K28Q015.datum235.translatedRoot Elkies28.K28Q015.datum236.translatedRoot
    Elkies28.K28Q015.datum234.exponent Elkies28.K28Q015.datum235.exponent Elkies28.K28Q015.datum236.exponent
    Elkies28.K28Q015.datum234.root Elkies28.K28Q015.datum235.root Elkies28.K28Q015.datum236.root
    23651 23652 23653
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum234 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum234 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum234 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum235 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum235 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum235 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum236 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum236 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum236 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23653, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137609) =
      [(23651, 2), (23652, 2), (23653, 2)])

/-- Fully split scalar CSR row 137610, above 270071. -/
theorem row_137610 : ordinaryPi (FullData.A.row (137610 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270071) := ⟨Elkies28.K28Q015.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137610 : Fin 149155) 270071
    Elkies28.K28Q015.datum243.translatedRoot Elkies28.K28Q015.datum244.translatedRoot Elkies28.K28Q015.datum245.translatedRoot
    Elkies28.K28Q015.datum243.exponent Elkies28.K28Q015.datum244.exponent Elkies28.K28Q015.datum245.exponent
    Elkies28.K28Q015.datum243.root Elkies28.K28Q015.datum244.root Elkies28.K28Q015.datum245.root
    23660 23661 23662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum243 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum243 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum243 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum244 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum244 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum244 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum245 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum245 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum245 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137610) =
      [(23660, 2), (23661, 2), (23662, 2)])

/-- Fully split scalar CSR row 137611, above 270167. -/
theorem row_137611 : ordinaryPi (FullData.A.row (137611 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270167) := ⟨Elkies28.K28Q015.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137611 : Fin 149155) 270167
    Elkies28.K28Q015.datum251.translatedRoot Elkies28.K28Q015.datum252.translatedRoot Elkies28.K28Q015.datum253.translatedRoot
    Elkies28.K28Q015.datum251.exponent Elkies28.K28Q015.datum252.exponent Elkies28.K28Q015.datum253.exponent
    Elkies28.K28Q015.datum251.root Elkies28.K28Q015.datum252.root Elkies28.K28Q015.datum253.root
    23668 23669 23670
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum251 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum251 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum251 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum252 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum252 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum252 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum253 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum253 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum253 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23670, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137611) =
      [(23668, 2), (23669, 2), (23670, 2)])

/-- Fully split scalar CSR row 137612, above 270191. -/
theorem row_137612 : ordinaryPi (FullData.A.row (137612 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270191) := ⟨Elkies28.K28Q015.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137612 : Fin 149155) 270191
    Elkies28.K28Q015.datum254.translatedRoot Elkies28.K28Q015.datum255.translatedRoot Elkies28.K28Q015.datum256.translatedRoot
    Elkies28.K28Q015.datum254.exponent Elkies28.K28Q015.datum255.exponent Elkies28.K28Q015.datum256.exponent
    Elkies28.K28Q015.datum254.root Elkies28.K28Q015.datum255.root Elkies28.K28Q015.datum256.root
    23671 23672 23673
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum254 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum254 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum254 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23671, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum255 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum255 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum255 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum256 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum256 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum256 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23673, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137612) =
      [(23671, 2), (23672, 2), (23673, 2)])

/-- Fully split scalar CSR row 137613, above 270229. -/
theorem row_137613 : ordinaryPi (FullData.A.row (137613 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270229) := ⟨Elkies28.K28Q015.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137613 : Fin 149155) 270229
    Elkies28.K28Q015.datum259.translatedRoot Elkies28.K28Q015.datum260.translatedRoot Elkies28.K28Q015.datum261.translatedRoot
    Elkies28.K28Q015.datum259.exponent Elkies28.K28Q015.datum260.exponent Elkies28.K28Q015.datum261.exponent
    Elkies28.K28Q015.datum259.root Elkies28.K28Q015.datum260.root Elkies28.K28Q015.datum261.root
    23676 23677 23678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum259 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum259 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum259 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum260 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum260 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum260 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum261 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum261 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum261 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137613) =
      [(23676, 2), (23677, 2), (23678, 2)])

/-- Fully split scalar CSR row 137614, above 270271. -/
theorem row_137614 : ordinaryPi (FullData.A.row (137614 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270271) := ⟨Elkies28.K28Q015.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137614 : Fin 149155) 270271
    Elkies28.K28Q015.datum264.translatedRoot Elkies28.K28Q015.datum265.translatedRoot Elkies28.K28Q015.datum266.translatedRoot
    Elkies28.K28Q015.datum264.exponent Elkies28.K28Q015.datum265.exponent Elkies28.K28Q015.datum266.exponent
    Elkies28.K28Q015.datum264.root Elkies28.K28Q015.datum265.root Elkies28.K28Q015.datum266.root
    23681 23682 23683
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum264 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum264 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum264 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum265 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum265 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum265 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23682, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum266 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum266 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum266 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23683, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137614) =
      [(23681, 2), (23682, 2), (23683, 2)])

/-- Fully split scalar CSR row 137615, above 270311. -/
theorem row_137615 : ordinaryPi (FullData.A.row (137615 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270311) := ⟨Elkies28.K28Q015.datum269.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137615 : Fin 149155) 270311
    Elkies28.K28Q015.datum269.translatedRoot Elkies28.K28Q015.datum270.translatedRoot Elkies28.K28Q015.datum271.translatedRoot
    Elkies28.K28Q015.datum269.exponent Elkies28.K28Q015.datum270.exponent Elkies28.K28Q015.datum271.exponent
    Elkies28.K28Q015.datum269.root Elkies28.K28Q015.datum270.root Elkies28.K28Q015.datum271.root
    23686 23687 23688
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum269 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum269 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum269 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23686, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum270 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum270 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum270 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23687, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum271 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum271 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum271 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum271 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum271 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23688, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137615) =
      [(23686, 2), (23687, 2), (23688, 2)])

/-- Fully split scalar CSR row 137616, above 270451. -/
theorem row_137616 : ordinaryPi (FullData.A.row (137616 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270451) := ⟨Elkies28.K28Q015.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137616 : Fin 149155) 270451
    Elkies28.K28Q015.datum277.translatedRoot Elkies28.K28Q015.datum278.translatedRoot Elkies28.K28Q015.datum279.translatedRoot
    Elkies28.K28Q015.datum277.exponent Elkies28.K28Q015.datum278.exponent Elkies28.K28Q015.datum279.exponent
    Elkies28.K28Q015.datum277.root Elkies28.K28Q015.datum278.root Elkies28.K28Q015.datum279.root
    23694 23695 23696
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum277 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum277 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum277 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23694, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum278 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum278 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum278 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23695, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum279 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum279 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum279 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23696, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137616) =
      [(23694, 2), (23695, 2), (23696, 2)])

/-- Fully split scalar CSR row 137617, above 270563. -/
theorem row_137617 : ordinaryPi (FullData.A.row (137617 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270563) := ⟨Elkies28.K28Q015.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137617 : Fin 149155) 270563
    Elkies28.K28Q015.datum284.translatedRoot Elkies28.K28Q015.datum285.translatedRoot Elkies28.K28Q015.datum286.translatedRoot
    Elkies28.K28Q015.datum284.exponent Elkies28.K28Q015.datum285.exponent Elkies28.K28Q015.datum286.exponent
    Elkies28.K28Q015.datum284.root Elkies28.K28Q015.datum285.root Elkies28.K28Q015.datum286.root
    23701 23702 23703
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum284 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum284 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum284 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum285 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum285 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum285 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23702, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum286 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum286 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum286 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23703, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137617) =
      [(23701, 2), (23702, 2), (23703, 2)])

/-- Fully split scalar CSR row 137618, above 270583. -/
theorem row_137618 : ordinaryPi (FullData.A.row (137618 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270583) := ⟨Elkies28.K28Q015.datum288.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137618 : Fin 149155) 270583
    Elkies28.K28Q015.datum288.translatedRoot Elkies28.K28Q015.datum289.translatedRoot Elkies28.K28Q015.datum290.translatedRoot
    Elkies28.K28Q015.datum288.exponent Elkies28.K28Q015.datum289.exponent Elkies28.K28Q015.datum290.exponent
    Elkies28.K28Q015.datum288.root Elkies28.K28Q015.datum289.root Elkies28.K28Q015.datum290.root
    23705 23706 23707
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum288 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum288 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum288 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum289 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum289 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum289 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum289 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum289 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23706, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum290 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum290 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum290 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23707, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137618) =
      [(23705, 2), (23706, 2), (23707, 2)])

/-- Fully split scalar CSR row 137619, above 270587. -/
theorem row_137619 : ordinaryPi (FullData.A.row (137619 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270587) := ⟨Elkies28.K28Q015.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137619 : Fin 149155) 270587
    Elkies28.K28Q015.datum291.translatedRoot Elkies28.K28Q015.datum292.translatedRoot Elkies28.K28Q015.datum293.translatedRoot
    Elkies28.K28Q015.datum291.exponent Elkies28.K28Q015.datum292.exponent Elkies28.K28Q015.datum293.exponent
    Elkies28.K28Q015.datum291.root Elkies28.K28Q015.datum292.root Elkies28.K28Q015.datum293.root
    23708 23709 23710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum291 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum291 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum291 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum292 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum292 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum292 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum293 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum293 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum293 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137619) =
      [(23708, 2), (23709, 2), (23710, 2)])

/-- Fully split scalar CSR row 137620, above 270659. -/
theorem row_137620 : ordinaryPi (FullData.A.row (137620 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270659) := ⟨Elkies28.K28Q015.datum298.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137620 : Fin 149155) 270659
    Elkies28.K28Q015.datum298.translatedRoot Elkies28.K28Q015.datum299.translatedRoot Elkies28.K28Q015.datum300.translatedRoot
    Elkies28.K28Q015.datum298.exponent Elkies28.K28Q015.datum299.exponent Elkies28.K28Q015.datum300.exponent
    Elkies28.K28Q015.datum298.root Elkies28.K28Q015.datum299.root Elkies28.K28Q015.datum300.root
    23715 23716 23717
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum298 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum298 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum298 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23715, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum299 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum299 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum299 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum300 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum300 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum300 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23717, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137620) =
      [(23715, 2), (23716, 2), (23717, 2)])

/-- Fully split scalar CSR row 137621, above 270667. -/
theorem row_137621 : ordinaryPi (FullData.A.row (137621 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270667) := ⟨Elkies28.K28Q015.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137621 : Fin 149155) 270667
    Elkies28.K28Q015.datum301.translatedRoot Elkies28.K28Q015.datum302.translatedRoot Elkies28.K28Q015.datum303.translatedRoot
    Elkies28.K28Q015.datum301.exponent Elkies28.K28Q015.datum302.exponent Elkies28.K28Q015.datum303.exponent
    Elkies28.K28Q015.datum301.root Elkies28.K28Q015.datum302.root Elkies28.K28Q015.datum303.root
    23718 23719 23720
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum301 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum301 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum301 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23718, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum302 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum302 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum302 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23719, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum303 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum303 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum303 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23720, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137621) =
      [(23718, 2), (23719, 2), (23720, 2)])

/-- Fully split scalar CSR row 137622, above 270679. -/
theorem row_137622 : ordinaryPi (FullData.A.row (137622 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270679) := ⟨Elkies28.K28Q015.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137622 : Fin 149155) 270679
    Elkies28.K28Q015.datum304.translatedRoot Elkies28.K28Q015.datum305.translatedRoot Elkies28.K28Q015.datum306.translatedRoot
    Elkies28.K28Q015.datum304.exponent Elkies28.K28Q015.datum305.exponent Elkies28.K28Q015.datum306.exponent
    Elkies28.K28Q015.datum304.root Elkies28.K28Q015.datum305.root Elkies28.K28Q015.datum306.root
    23721 23722 23723
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum304 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum304 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum304 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum305 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum305 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum305 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum306 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum306 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum306 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23723, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137622) =
      [(23721, 2), (23722, 2), (23723, 2)])

/-- Fully split scalar CSR row 137623, above 270689. -/
theorem row_137623 : ordinaryPi (FullData.A.row (137623 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270689) := ⟨Elkies28.K28Q015.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137623 : Fin 149155) 270689
    Elkies28.K28Q015.datum307.translatedRoot Elkies28.K28Q015.datum308.translatedRoot Elkies28.K28Q015.datum309.translatedRoot
    Elkies28.K28Q015.datum307.exponent Elkies28.K28Q015.datum308.exponent Elkies28.K28Q015.datum309.exponent
    Elkies28.K28Q015.datum307.root Elkies28.K28Q015.datum308.root Elkies28.K28Q015.datum309.root
    23724 23725 23726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum307 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum307 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum307 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum308 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum308 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum308 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum309 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum309 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum309 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137623) =
      [(23724, 2), (23725, 2), (23726, 2)])

/-- Fully split scalar CSR row 137624, above 270719. -/
theorem row_137624 : ordinaryPi (FullData.A.row (137624 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270719) := ⟨Elkies28.K28Q015.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137624 : Fin 149155) 270719
    Elkies28.K28Q015.datum311.translatedRoot Elkies28.K28Q015.datum312.translatedRoot Elkies28.K28Q015.datum313.translatedRoot
    Elkies28.K28Q015.datum311.exponent Elkies28.K28Q015.datum312.exponent Elkies28.K28Q015.datum313.exponent
    Elkies28.K28Q015.datum311.root Elkies28.K28Q015.datum312.root Elkies28.K28Q015.datum313.root
    23728 23729 23730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum311 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum311 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum311 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum312 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum312 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum312 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum313 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum313 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum313 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137624) =
      [(23728, 2), (23729, 2), (23730, 2)])

/-- Fully split scalar CSR row 137625, above 270737. -/
theorem row_137625 : ordinaryPi (FullData.A.row (137625 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270737) := ⟨Elkies28.K28Q015.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137625 : Fin 149155) 270737
    Elkies28.K28Q015.datum314.translatedRoot Elkies28.K28Q015.datum315.translatedRoot Elkies28.K28Q015.datum316.translatedRoot
    Elkies28.K28Q015.datum314.exponent Elkies28.K28Q015.datum315.exponent Elkies28.K28Q015.datum316.exponent
    Elkies28.K28Q015.datum314.root Elkies28.K28Q015.datum315.root Elkies28.K28Q015.datum316.root
    23731 23732 23733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum314 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum314 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum314 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum315 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum315 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum315 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum316 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum316 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum316 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137625) =
      [(23731, 2), (23732, 2), (23733, 2)])

/-- Fully split scalar CSR row 137626, above 270833. -/
theorem row_137626 : ordinaryPi (FullData.A.row (137626 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270833) := ⟨Elkies28.K28Q015.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137626 : Fin 149155) 270833
    Elkies28.K28Q015.datum322.translatedRoot Elkies28.K28Q015.datum323.translatedRoot Elkies28.K28Q015.datum324.translatedRoot
    Elkies28.K28Q015.datum322.exponent Elkies28.K28Q015.datum323.exponent Elkies28.K28Q015.datum324.exponent
    Elkies28.K28Q015.datum322.root Elkies28.K28Q015.datum323.root Elkies28.K28Q015.datum324.root
    23739 23740 23741
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum322 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum322 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum322 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23739, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum323 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum323 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum323 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum324 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum324 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum324 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23741, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137626) =
      [(23739, 2), (23740, 2), (23741, 2)])

/-- Fully split scalar CSR row 137627, above 270841. -/
theorem row_137627 : ordinaryPi (FullData.A.row (137627 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270841) := ⟨Elkies28.K28Q015.datum325.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137627 : Fin 149155) 270841
    Elkies28.K28Q015.datum325.translatedRoot Elkies28.K28Q015.datum326.translatedRoot Elkies28.K28Q015.datum327.translatedRoot
    Elkies28.K28Q015.datum325.exponent Elkies28.K28Q015.datum326.exponent Elkies28.K28Q015.datum327.exponent
    Elkies28.K28Q015.datum325.root Elkies28.K28Q015.datum326.root Elkies28.K28Q015.datum327.root
    23742 23743 23744
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum325 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum325 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum325 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum326 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum326 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum326 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23743, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum327 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum327 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum327 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23744, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137627) =
      [(23742, 2), (23743, 2), (23744, 2)])

/-- Fully split scalar CSR row 137628, above 270899. -/
theorem row_137628 : ordinaryPi (FullData.A.row (137628 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270899) := ⟨Elkies28.K28Q015.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137628 : Fin 149155) 270899
    Elkies28.K28Q015.datum328.translatedRoot Elkies28.K28Q015.datum329.translatedRoot Elkies28.K28Q015.datum330.translatedRoot
    Elkies28.K28Q015.datum328.exponent Elkies28.K28Q015.datum329.exponent Elkies28.K28Q015.datum330.exponent
    Elkies28.K28Q015.datum328.root Elkies28.K28Q015.datum329.root Elkies28.K28Q015.datum330.root
    23745 23746 23747
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum328 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum328 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum328 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum329 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum329 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum329 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum330 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum330 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum330 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23747, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137628) =
      [(23745, 2), (23746, 2), (23747, 2)])

/-- Fully split scalar CSR row 137629, above 270953. -/
theorem row_137629 : ordinaryPi (FullData.A.row (137629 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 270953) := ⟨Elkies28.K28Q015.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137629 : Fin 149155) 270953
    Elkies28.K28Q015.datum334.translatedRoot Elkies28.K28Q015.datum335.translatedRoot Elkies28.K28Q015.datum336.translatedRoot
    Elkies28.K28Q015.datum334.exponent Elkies28.K28Q015.datum335.exponent Elkies28.K28Q015.datum336.exponent
    Elkies28.K28Q015.datum334.root Elkies28.K28Q015.datum335.root Elkies28.K28Q015.datum336.root
    23751 23752 23753
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum334 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum334 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum334 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23751, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum335 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum335 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum335 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum336 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum336 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum336 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23753, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137629) =
      [(23751, 2), (23752, 2), (23753, 2)])

/-- Fully split scalar CSR row 137630, above 271021. -/
theorem row_137630 : ordinaryPi (FullData.A.row (137630 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271021) := ⟨Elkies28.K28Q015.datum339.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137630 : Fin 149155) 271021
    Elkies28.K28Q015.datum339.translatedRoot Elkies28.K28Q015.datum340.translatedRoot Elkies28.K28Q015.datum341.translatedRoot
    Elkies28.K28Q015.datum339.exponent Elkies28.K28Q015.datum340.exponent Elkies28.K28Q015.datum341.exponent
    Elkies28.K28Q015.datum339.root Elkies28.K28Q015.datum340.root Elkies28.K28Q015.datum341.root
    23756 23757 23758
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum339 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum339 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum339 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23756, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum340 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum340 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum340 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum341 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum341 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum341 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23758, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137630) =
      [(23756, 2), (23757, 2), (23758, 2)])

/-- Fully split scalar CSR row 137631, above 271057. -/
theorem row_137631 : ordinaryPi (FullData.A.row (137631 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271057) := ⟨Elkies28.K28Q015.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137631 : Fin 149155) 271057
    Elkies28.K28Q015.datum344.translatedRoot Elkies28.K28Q015.datum345.translatedRoot Elkies28.K28Q015.datum346.translatedRoot
    Elkies28.K28Q015.datum344.exponent Elkies28.K28Q015.datum345.exponent Elkies28.K28Q015.datum346.exponent
    Elkies28.K28Q015.datum344.root Elkies28.K28Q015.datum345.root Elkies28.K28Q015.datum346.root
    23761 23762 23763
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum344 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum344 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum344 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23761, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum345 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum345 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum345 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum346 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum346 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum346 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23763, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137631) =
      [(23761, 2), (23762, 2), (23763, 2)])

/-- Fully split scalar CSR row 137632, above 271079. -/
theorem row_137632 : ordinaryPi (FullData.A.row (137632 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271079) := ⟨Elkies28.K28Q015.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137632 : Fin 149155) 271079
    Elkies28.K28Q015.datum348.translatedRoot Elkies28.K28Q015.datum349.translatedRoot Elkies28.K28Q015.datum350.translatedRoot
    Elkies28.K28Q015.datum348.exponent Elkies28.K28Q015.datum349.exponent Elkies28.K28Q015.datum350.exponent
    Elkies28.K28Q015.datum348.root Elkies28.K28Q015.datum349.root Elkies28.K28Q015.datum350.root
    23765 23766 23767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum348 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum348 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum348 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum349 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum349 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum349 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum350 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum350 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum350 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137632) =
      [(23765, 2), (23766, 2), (23767, 2)])

/-- Fully split scalar CSR row 137633, above 271277. -/
theorem row_137633 : ordinaryPi (FullData.A.row (137633 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271277) := ⟨Elkies28.K28Q015.datum362.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137633 : Fin 149155) 271277
    Elkies28.K28Q015.datum362.translatedRoot Elkies28.K28Q015.datum363.translatedRoot Elkies28.K28Q015.datum364.translatedRoot
    Elkies28.K28Q015.datum362.exponent Elkies28.K28Q015.datum363.exponent Elkies28.K28Q015.datum364.exponent
    Elkies28.K28Q015.datum362.root Elkies28.K28Q015.datum363.root Elkies28.K28Q015.datum364.root
    23779 23780 23781
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum362 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum362 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum362 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum363 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum363 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum363 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum364 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum364 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum364 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23781, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137633) =
      [(23779, 2), (23780, 2), (23781, 2)])

/-- Fully split scalar CSR row 137634, above 271357. -/
theorem row_137634 : ordinaryPi (FullData.A.row (137634 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271357) := ⟨Elkies28.K28Q015.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137634 : Fin 149155) 271357
    Elkies28.K28Q015.datum367.translatedRoot Elkies28.K28Q015.datum368.translatedRoot Elkies28.K28Q015.datum369.translatedRoot
    Elkies28.K28Q015.datum367.exponent Elkies28.K28Q015.datum368.exponent Elkies28.K28Q015.datum369.exponent
    Elkies28.K28Q015.datum367.root Elkies28.K28Q015.datum368.root Elkies28.K28Q015.datum369.root
    23784 23785 23786
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum367 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum367 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum367 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23784, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum368 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum368 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum368 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum369 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum369 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum369 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23786, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137634) =
      [(23784, 2), (23785, 2), (23786, 2)])

/-- Fully split scalar CSR row 137635, above 271489. -/
theorem row_137635 : ordinaryPi (FullData.A.row (137635 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271489) := ⟨Elkies28.K28Q015.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137635 : Fin 149155) 271489
    Elkies28.K28Q015.datum377.translatedRoot Elkies28.K28Q015.datum378.translatedRoot Elkies28.K28Q015.datum379.translatedRoot
    Elkies28.K28Q015.datum377.exponent Elkies28.K28Q015.datum378.exponent Elkies28.K28Q015.datum379.exponent
    Elkies28.K28Q015.datum377.root Elkies28.K28Q015.datum378.root Elkies28.K28Q015.datum379.root
    23794 23795 23796
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum377 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum377 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum377 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum378 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum378 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum378 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum379 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum379 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum379 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23796, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137635) =
      [(23794, 2), (23795, 2), (23796, 2)])

/-- Fully split scalar CSR row 137636, above 271517. -/
theorem row_137636 : ordinaryPi (FullData.A.row (137636 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271517) := ⟨Elkies28.K28Q015.datum380.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137636 : Fin 149155) 271517
    Elkies28.K28Q015.datum380.translatedRoot Elkies28.K28Q015.datum381.translatedRoot Elkies28.K28Q015.datum382.translatedRoot
    Elkies28.K28Q015.datum380.exponent Elkies28.K28Q015.datum381.exponent Elkies28.K28Q015.datum382.exponent
    Elkies28.K28Q015.datum380.root Elkies28.K28Q015.datum381.root Elkies28.K28Q015.datum382.root
    23797 23798 23799
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum380 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum380 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum380 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum380 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum380 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum381 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum381 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum381 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum381 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum381 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum382 ∈ Elkies28.K28C118.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum382 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum382 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23799, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137636) =
      [(23797, 2), (23798, 2), (23799, 2)])

/-- Fully split scalar CSR row 137637, above 271693. -/
theorem row_137637 : ordinaryPi (FullData.A.row (137637 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271693) := ⟨Elkies28.K28Q015.datum387.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137637 : Fin 149155) 271693
    Elkies28.K28Q015.datum387.translatedRoot Elkies28.K28Q015.datum388.translatedRoot Elkies28.K28Q015.datum389.translatedRoot
    Elkies28.K28Q015.datum387.exponent Elkies28.K28Q015.datum388.exponent Elkies28.K28Q015.datum389.exponent
    Elkies28.K28Q015.datum387.root Elkies28.K28Q015.datum388.root Elkies28.K28Q015.datum389.root
    23804 23805 23806
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum387 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum387 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum387 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23804, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum388 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum388 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum388 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23805, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum389 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum389 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum389 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q015.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23806, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137637) =
      [(23804, 2), (23805, 2), (23806, 2)])

/-- Fully split scalar CSR row 137638, above 271867. -/
theorem row_137638 : ordinaryPi (FullData.A.row (137638 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271867) := ⟨Elkies28.K28Q016.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137638 : Fin 149155) 271867
    Elkies28.K28Q016.datum001.translatedRoot Elkies28.K28Q016.datum002.translatedRoot Elkies28.K28Q016.datum003.translatedRoot
    Elkies28.K28Q016.datum001.exponent Elkies28.K28Q016.datum002.exponent Elkies28.K28Q016.datum003.exponent
    Elkies28.K28Q016.datum001.root Elkies28.K28Q016.datum002.root Elkies28.K28Q016.datum003.root
    23818 23819 23820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum001 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum001 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum002 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum002 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum003 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum003 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137638) =
      [(23818, 2), (23819, 2), (23820, 2)])

/-- Fully split scalar CSR row 137639, above 271969. -/
theorem row_137639 : ordinaryPi (FullData.A.row (137639 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 271969) := ⟨Elkies28.K28Q016.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137639 : Fin 149155) 271969
    Elkies28.K28Q016.datum007.translatedRoot Elkies28.K28Q016.datum008.translatedRoot Elkies28.K28Q016.datum009.translatedRoot
    Elkies28.K28Q016.datum007.exponent Elkies28.K28Q016.datum008.exponent Elkies28.K28Q016.datum009.exponent
    Elkies28.K28Q016.datum007.root Elkies28.K28Q016.datum008.root Elkies28.K28Q016.datum009.root
    23824 23825 23826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum007 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum007 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum008 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum008 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum009 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum009 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137639) =
      [(23824, 2), (23825, 2), (23826, 2)])

/-- Fully split scalar CSR row 137640, above 272039. -/
theorem row_137640 : ordinaryPi (FullData.A.row (137640 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272039) := ⟨Elkies28.K28Q016.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137640 : Fin 149155) 272039
    Elkies28.K28Q016.datum012.translatedRoot Elkies28.K28Q016.datum013.translatedRoot Elkies28.K28Q016.datum014.translatedRoot
    Elkies28.K28Q016.datum012.exponent Elkies28.K28Q016.datum013.exponent Elkies28.K28Q016.datum014.exponent
    Elkies28.K28Q016.datum012.root Elkies28.K28Q016.datum013.root Elkies28.K28Q016.datum014.root
    23829 23830 23831
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum012 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum012 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum013 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum013 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23830, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum014 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum014 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23831, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137640) =
      [(23829, 2), (23830, 2), (23831, 2)])

/-- Fully split scalar CSR row 137641, above 272203. -/
theorem row_137641 : ordinaryPi (FullData.A.row (137641 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272203) := ⟨Elkies28.K28Q016.datum020.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137641 : Fin 149155) 272203
    Elkies28.K28Q016.datum020.translatedRoot Elkies28.K28Q016.datum021.translatedRoot Elkies28.K28Q016.datum022.translatedRoot
    Elkies28.K28Q016.datum020.exponent Elkies28.K28Q016.datum021.exponent Elkies28.K28Q016.datum022.exponent
    Elkies28.K28Q016.datum020.root Elkies28.K28Q016.datum021.root Elkies28.K28Q016.datum022.root
    23837 23838 23839
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum020 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum020 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23837, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum021 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum021 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum022 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum022 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum022 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23839, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137641) =
      [(23837, 2), (23838, 2), (23839, 2)])

/-- Fully split scalar CSR row 137642, above 272299. -/
theorem row_137642 : ordinaryPi (FullData.A.row (137642 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272299) := ⟨Elkies28.K28Q016.datum026.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137642 : Fin 149155) 272299
    Elkies28.K28Q016.datum026.translatedRoot Elkies28.K28Q016.datum027.translatedRoot Elkies28.K28Q016.datum028.translatedRoot
    Elkies28.K28Q016.datum026.exponent Elkies28.K28Q016.datum027.exponent Elkies28.K28Q016.datum028.exponent
    Elkies28.K28Q016.datum026.root Elkies28.K28Q016.datum027.root Elkies28.K28Q016.datum028.root
    23843 23844 23845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum026 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum026 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum027 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum027 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum028 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum028 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137642) =
      [(23843, 2), (23844, 2), (23845, 2)])

/-- Fully split scalar CSR row 137643, above 272329. -/
theorem row_137643 : ordinaryPi (FullData.A.row (137643 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272329) := ⟨Elkies28.K28Q016.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137643 : Fin 149155) 272329
    Elkies28.K28Q016.datum030.translatedRoot Elkies28.K28Q016.datum031.translatedRoot Elkies28.K28Q016.datum032.translatedRoot
    Elkies28.K28Q016.datum030.exponent Elkies28.K28Q016.datum031.exponent Elkies28.K28Q016.datum032.exponent
    Elkies28.K28Q016.datum030.root Elkies28.K28Q016.datum031.root Elkies28.K28Q016.datum032.root
    23847 23848 23849
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum030 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum030 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum030 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23847, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum031 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum031 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum031 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23848, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum032 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum032 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23849, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137643) =
      [(23847, 2), (23848, 2), (23849, 2)])

/-- Fully split scalar CSR row 137644, above 272333. -/
theorem row_137644 : ordinaryPi (FullData.A.row (137644 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272333) := ⟨Elkies28.K28Q016.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137644 : Fin 149155) 272333
    Elkies28.K28Q016.datum033.translatedRoot Elkies28.K28Q016.datum034.translatedRoot Elkies28.K28Q016.datum035.translatedRoot
    Elkies28.K28Q016.datum033.exponent Elkies28.K28Q016.datum034.exponent Elkies28.K28Q016.datum035.exponent
    Elkies28.K28Q016.datum033.root Elkies28.K28Q016.datum034.root Elkies28.K28Q016.datum035.root
    23850 23851 23852
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum033 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum033 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum034 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum034 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23851, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum035 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum035 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23852, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137644) =
      [(23850, 2), (23851, 2), (23852, 2)])

/-- Fully split scalar CSR row 137645, above 272411. -/
theorem row_137645 : ordinaryPi (FullData.A.row (137645 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 272411) := ⟨Elkies28.K28Q016.datum042.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (137645 : Fin 149155) 272411
    Elkies28.K28Q016.datum042.translatedRoot Elkies28.K28Q016.datum043.translatedRoot Elkies28.K28Q016.datum044.translatedRoot
    Elkies28.K28Q016.datum042.exponent Elkies28.K28Q016.datum043.exponent Elkies28.K28Q016.datum044.exponent
    Elkies28.K28Q016.datum042.root Elkies28.K28Q016.datum043.root Elkies28.K28Q016.datum044.root
    23859 23860 23861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum042 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum042 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum043 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum043 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum043 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum044 ∈ Elkies28.K28C119.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum044 ∈ Elkies28.K28T00N014.rawData := by
        rw [Elkies28.K28T00N014.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨23861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 137645) =
      [(23859, 2), (23860, 2), (23861, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
