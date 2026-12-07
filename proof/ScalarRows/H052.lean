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
/-- Fully split scalar CSR row 138846, above 366853. -/
theorem row_138846 : ordinaryPi (FullData.A.row (138846 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366853) := ⟨Elkies28.K28Q034.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138846 : Fin 149155) 366853
    Elkies28.K28Q034.datum235.translatedRoot Elkies28.K28Q034.datum236.translatedRoot Elkies28.K28Q034.datum237.translatedRoot
    Elkies28.K28Q034.datum235.exponent Elkies28.K28Q034.datum236.exponent Elkies28.K28Q034.datum237.exponent
    Elkies28.K28Q034.datum235.root Elkies28.K28Q034.datum236.root Elkies28.K28Q034.datum237.root
    31252 31253 31254
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum235 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum235 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31252, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum236 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum236 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31253, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum237 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum237 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31254, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138846) =
      [(31252, 2), (31253, 2), (31254, 2)])

/-- Fully split scalar CSR row 138847, above 366907. -/
theorem row_138847 : ordinaryPi (FullData.A.row (138847 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366907) := ⟨Elkies28.K28Q034.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138847 : Fin 149155) 366907
    Elkies28.K28Q034.datum243.translatedRoot Elkies28.K28Q034.datum244.translatedRoot Elkies28.K28Q034.datum245.translatedRoot
    Elkies28.K28Q034.datum243.exponent Elkies28.K28Q034.datum244.exponent Elkies28.K28Q034.datum245.exponent
    Elkies28.K28Q034.datum243.root Elkies28.K28Q034.datum244.root Elkies28.K28Q034.datum245.root
    31260 31261 31262
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum243 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum243 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum244 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum244 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31261, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum245 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum245 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum245 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31262, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138847) =
      [(31260, 2), (31261, 2), (31262, 2)])

/-- Fully split scalar CSR row 138848, above 366917. -/
theorem row_138848 : ordinaryPi (FullData.A.row (138848 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366917) := ⟨Elkies28.K28Q034.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138848 : Fin 149155) 366917
    Elkies28.K28Q034.datum246.translatedRoot Elkies28.K28Q034.datum247.translatedRoot Elkies28.K28Q034.datum248.translatedRoot
    Elkies28.K28Q034.datum246.exponent Elkies28.K28Q034.datum247.exponent Elkies28.K28Q034.datum248.exponent
    Elkies28.K28Q034.datum246.root Elkies28.K28Q034.datum247.root Elkies28.K28Q034.datum248.root
    31263 31264 31265
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum246 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum246 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31263, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum247 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum247 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31264, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum248 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum248 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum248 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31265, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138848) =
      [(31263, 2), (31264, 2), (31265, 2)])

/-- Fully split scalar CSR row 138849, above 366941. -/
theorem row_138849 : ordinaryPi (FullData.A.row (138849 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366941) := ⟨Elkies28.K28Q034.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138849 : Fin 149155) 366941
    Elkies28.K28Q034.datum250.translatedRoot Elkies28.K28Q034.datum251.translatedRoot Elkies28.K28Q034.datum252.translatedRoot
    Elkies28.K28Q034.datum250.exponent Elkies28.K28Q034.datum251.exponent Elkies28.K28Q034.datum252.exponent
    Elkies28.K28Q034.datum250.root Elkies28.K28Q034.datum251.root Elkies28.K28Q034.datum252.root
    31267 31268 31269
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum250 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum250 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31267, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum251 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum251 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum252 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum252 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31269, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138849) =
      [(31267, 2), (31268, 2), (31269, 2)])

/-- Fully split scalar CSR row 138850, above 366967. -/
theorem row_138850 : ordinaryPi (FullData.A.row (138850 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 366967) := ⟨Elkies28.K28Q034.datum253.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138850 : Fin 149155) 366967
    Elkies28.K28Q034.datum253.translatedRoot Elkies28.K28Q034.datum254.translatedRoot Elkies28.K28Q034.datum255.translatedRoot
    Elkies28.K28Q034.datum253.exponent Elkies28.K28Q034.datum254.exponent Elkies28.K28Q034.datum255.exponent
    Elkies28.K28Q034.datum253.root Elkies28.K28Q034.datum254.root Elkies28.K28Q034.datum255.root
    31270 31271 31272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum253 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum253 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum254 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum254 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum255 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum255 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138850) =
      [(31270, 2), (31271, 2), (31272, 2)])

/-- Fully split scalar CSR row 138851, above 367021. -/
theorem row_138851 : ordinaryPi (FullData.A.row (138851 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367021) := ⟨Elkies28.K28Q034.datum260.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138851 : Fin 149155) 367021
    Elkies28.K28Q034.datum260.translatedRoot Elkies28.K28Q034.datum261.translatedRoot Elkies28.K28Q034.datum262.translatedRoot
    Elkies28.K28Q034.datum260.exponent Elkies28.K28Q034.datum261.exponent Elkies28.K28Q034.datum262.exponent
    Elkies28.K28Q034.datum260.root Elkies28.K28Q034.datum261.root Elkies28.K28Q034.datum262.root
    31277 31278 31279
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum260 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum260 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum261 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum261 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum262 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum262 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum262 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum262 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum262 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31279, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138851) =
      [(31277, 2), (31278, 2), (31279, 2)])

/-- Fully split scalar CSR row 138852, above 367033. -/
theorem row_138852 : ordinaryPi (FullData.A.row (138852 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367033) := ⟨Elkies28.K28Q034.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138852 : Fin 149155) 367033
    Elkies28.K28Q034.datum264.translatedRoot Elkies28.K28Q034.datum265.translatedRoot Elkies28.K28Q034.datum266.translatedRoot
    Elkies28.K28Q034.datum264.exponent Elkies28.K28Q034.datum265.exponent Elkies28.K28Q034.datum266.exponent
    Elkies28.K28Q034.datum264.root Elkies28.K28Q034.datum265.root Elkies28.K28Q034.datum266.root
    31281 31282 31283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum264 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum264 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum265 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum265 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum266 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum266 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138852) =
      [(31281, 2), (31282, 2), (31283, 2)])

/-- Fully split scalar CSR row 138853, above 367069. -/
theorem row_138853 : ordinaryPi (FullData.A.row (138853 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367069) := ⟨Elkies28.K28Q034.datum267.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138853 : Fin 149155) 367069
    Elkies28.K28Q034.datum267.translatedRoot Elkies28.K28Q034.datum268.translatedRoot Elkies28.K28Q034.datum269.translatedRoot
    Elkies28.K28Q034.datum267.exponent Elkies28.K28Q034.datum268.exponent Elkies28.K28Q034.datum269.exponent
    Elkies28.K28Q034.datum267.root Elkies28.K28Q034.datum268.root Elkies28.K28Q034.datum269.root
    31284 31285 31286
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum267 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum267 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31284, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum268 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum268 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31285, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum269 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum269 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum269 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31286, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138853) =
      [(31284, 2), (31285, 2), (31286, 2)])

/-- Fully split scalar CSR row 138854, above 367139. -/
theorem row_138854 : ordinaryPi (FullData.A.row (138854 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367139) := ⟨Elkies28.K28Q034.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138854 : Fin 149155) 367139
    Elkies28.K28Q034.datum272.translatedRoot Elkies28.K28Q034.datum273.translatedRoot Elkies28.K28Q034.datum274.translatedRoot
    Elkies28.K28Q034.datum272.exponent Elkies28.K28Q034.datum273.exponent Elkies28.K28Q034.datum274.exponent
    Elkies28.K28Q034.datum272.root Elkies28.K28Q034.datum273.root Elkies28.K28Q034.datum274.root
    31289 31290 31291
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum272 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum272 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31289, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum273 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum273 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31290, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum274 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum274 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31291, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138854) =
      [(31289, 2), (31290, 2), (31291, 2)])

/-- Fully split scalar CSR row 138855, above 367163. -/
theorem row_138855 : ordinaryPi (FullData.A.row (138855 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367163) := ⟨Elkies28.K28Q034.datum275.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138855 : Fin 149155) 367163
    Elkies28.K28Q034.datum275.translatedRoot Elkies28.K28Q034.datum276.translatedRoot Elkies28.K28Q034.datum277.translatedRoot
    Elkies28.K28Q034.datum275.exponent Elkies28.K28Q034.datum276.exponent Elkies28.K28Q034.datum277.exponent
    Elkies28.K28Q034.datum275.root Elkies28.K28Q034.datum276.root Elkies28.K28Q034.datum277.root
    31292 31293 31294
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31292, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum276 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum276 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum276 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31293, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum277 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum277 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31294, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138855) =
      [(31292, 2), (31293, 2), (31294, 2)])

/-- Fully split scalar CSR row 138856, above 367207. -/
theorem row_138856 : ordinaryPi (FullData.A.row (138856 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367207) := ⟨Elkies28.K28Q034.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138856 : Fin 149155) 367207
    Elkies28.K28Q034.datum279.translatedRoot Elkies28.K28Q034.datum280.translatedRoot Elkies28.K28Q034.datum281.translatedRoot
    Elkies28.K28Q034.datum279.exponent Elkies28.K28Q034.datum280.exponent Elkies28.K28Q034.datum281.exponent
    Elkies28.K28Q034.datum279.root Elkies28.K28Q034.datum280.root Elkies28.K28Q034.datum281.root
    31296 31297 31298
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum279 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum279 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31296, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum280 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum280 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31297, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum281 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum281 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31298, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138856) =
      [(31296, 2), (31297, 2), (31298, 2)])

/-- Fully split scalar CSR row 138857, above 367261. -/
theorem row_138857 : ordinaryPi (FullData.A.row (138857 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367261) := ⟨Elkies28.K28Q034.datum284.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138857 : Fin 149155) 367261
    Elkies28.K28Q034.datum284.translatedRoot Elkies28.K28Q034.datum285.translatedRoot Elkies28.K28Q034.datum286.translatedRoot
    Elkies28.K28Q034.datum284.exponent Elkies28.K28Q034.datum285.exponent Elkies28.K28Q034.datum286.exponent
    Elkies28.K28Q034.datum284.root Elkies28.K28Q034.datum285.root Elkies28.K28Q034.datum286.root
    31301 31302 31303
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum284 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum284 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum284 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31301, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum285 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum285 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum285 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31302, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum286 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum286 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31303, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138857) =
      [(31301, 2), (31302, 2), (31303, 2)])

/-- Fully split scalar CSR row 138858, above 367357. -/
theorem row_138858 : ordinaryPi (FullData.A.row (138858 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367357) := ⟨Elkies28.K28Q034.datum290.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138858 : Fin 149155) 367357
    Elkies28.K28Q034.datum290.translatedRoot Elkies28.K28Q034.datum291.translatedRoot Elkies28.K28Q034.datum292.translatedRoot
    Elkies28.K28Q034.datum290.exponent Elkies28.K28Q034.datum291.exponent Elkies28.K28Q034.datum292.exponent
    Elkies28.K28Q034.datum290.root Elkies28.K28Q034.datum291.root Elkies28.K28Q034.datum292.root
    31307 31308 31309
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum290 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum290 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum290 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum290 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum290 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31307, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum291 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum291 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum292 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum292 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31309, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138858) =
      [(31307, 2), (31308, 2), (31309, 2)])

/-- Fully split scalar CSR row 138859, above 367369. -/
theorem row_138859 : ordinaryPi (FullData.A.row (138859 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367369) := ⟨Elkies28.K28Q034.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138859 : Fin 149155) 367369
    Elkies28.K28Q034.datum293.translatedRoot Elkies28.K28Q034.datum294.translatedRoot Elkies28.K28Q034.datum295.translatedRoot
    Elkies28.K28Q034.datum293.exponent Elkies28.K28Q034.datum294.exponent Elkies28.K28Q034.datum295.exponent
    Elkies28.K28Q034.datum293.root Elkies28.K28Q034.datum294.root Elkies28.K28Q034.datum295.root
    31310 31311 31312
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum293 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum293 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum294 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum294 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31311, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum295 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum295 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum295 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31312, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138859) =
      [(31310, 2), (31311, 2), (31312, 2)])

/-- Fully split scalar CSR row 138860, above 367541. -/
theorem row_138860 : ordinaryPi (FullData.A.row (138860 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367541) := ⟨Elkies28.K28Q034.datum302.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138860 : Fin 149155) 367541
    Elkies28.K28Q034.datum302.translatedRoot Elkies28.K28Q034.datum303.translatedRoot Elkies28.K28Q034.datum304.translatedRoot
    Elkies28.K28Q034.datum302.exponent Elkies28.K28Q034.datum303.exponent Elkies28.K28Q034.datum304.exponent
    Elkies28.K28Q034.datum302.root Elkies28.K28Q034.datum303.root Elkies28.K28Q034.datum304.root
    31319 31320 31321
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum302 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum302 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum303 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum303 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum304 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum304 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31321, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138860) =
      [(31319, 2), (31320, 2), (31321, 2)])

/-- Fully split scalar CSR row 138861, above 367613. -/
theorem row_138861 : ordinaryPi (FullData.A.row (138861 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367613) := ⟨Elkies28.K28Q034.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138861 : Fin 149155) 367613
    Elkies28.K28Q034.datum309.translatedRoot Elkies28.K28Q034.datum310.translatedRoot Elkies28.K28Q034.datum311.translatedRoot
    Elkies28.K28Q034.datum309.exponent Elkies28.K28Q034.datum310.exponent Elkies28.K28Q034.datum311.exponent
    Elkies28.K28Q034.datum309.root Elkies28.K28Q034.datum310.root Elkies28.K28Q034.datum311.root
    31326 31327 31328
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum309 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum309 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31326, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum310 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum310 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum311 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum311 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31328, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138861) =
      [(31326, 2), (31327, 2), (31328, 2)])

/-- Fully split scalar CSR row 138862, above 367687. -/
theorem row_138862 : ordinaryPi (FullData.A.row (138862 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367687) := ⟨Elkies28.K28Q034.datum315.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138862 : Fin 149155) 367687
    Elkies28.K28Q034.datum315.translatedRoot Elkies28.K28Q034.datum316.translatedRoot Elkies28.K28Q034.datum317.translatedRoot
    Elkies28.K28Q034.datum315.exponent Elkies28.K28Q034.datum316.exponent Elkies28.K28Q034.datum317.exponent
    Elkies28.K28Q034.datum315.root Elkies28.K28Q034.datum316.root Elkies28.K28Q034.datum317.root
    31332 31333 31334
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum315 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum315 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31332, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum316 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum316 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum317 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum317 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31334, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138862) =
      [(31332, 2), (31333, 2), (31334, 2)])

/-- Fully split scalar CSR row 138863, above 367789. -/
theorem row_138863 : ordinaryPi (FullData.A.row (138863 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367789) := ⟨Elkies28.K28Q034.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138863 : Fin 149155) 367789
    Elkies28.K28Q034.datum320.translatedRoot Elkies28.K28Q034.datum321.translatedRoot Elkies28.K28Q034.datum322.translatedRoot
    Elkies28.K28Q034.datum320.exponent Elkies28.K28Q034.datum321.exponent Elkies28.K28Q034.datum322.exponent
    Elkies28.K28Q034.datum320.root Elkies28.K28Q034.datum321.root Elkies28.K28Q034.datum322.root
    31337 31338 31339
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum320 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum320 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31337, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum321 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum321 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum322 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum322 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31339, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138863) =
      [(31337, 2), (31338, 2), (31339, 2)])

/-- Fully split scalar CSR row 138864, above 367819. -/
theorem row_138864 : ordinaryPi (FullData.A.row (138864 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367819) := ⟨Elkies28.K28Q034.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138864 : Fin 149155) 367819
    Elkies28.K28Q034.datum323.translatedRoot Elkies28.K28Q034.datum324.translatedRoot Elkies28.K28Q034.datum325.translatedRoot
    Elkies28.K28Q034.datum323.exponent Elkies28.K28Q034.datum324.exponent Elkies28.K28Q034.datum325.exponent
    Elkies28.K28Q034.datum323.root Elkies28.K28Q034.datum324.root Elkies28.K28Q034.datum325.root
    31340 31341 31342
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum323 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum323 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31340, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum324 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum324 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum325 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum325 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31342, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138864) =
      [(31340, 2), (31341, 2), (31342, 2)])

/-- Fully split scalar CSR row 138865, above 367849. -/
theorem row_138865 : ordinaryPi (FullData.A.row (138865 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367849) := ⟨Elkies28.K28Q034.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138865 : Fin 149155) 367849
    Elkies28.K28Q034.datum329.translatedRoot Elkies28.K28Q034.datum330.translatedRoot Elkies28.K28Q034.datum331.translatedRoot
    Elkies28.K28Q034.datum329.exponent Elkies28.K28Q034.datum330.exponent Elkies28.K28Q034.datum331.exponent
    Elkies28.K28Q034.datum329.root Elkies28.K28Q034.datum330.root Elkies28.K28Q034.datum331.root
    31346 31347 31348
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum329 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum329 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum330 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum330 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum331 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum331 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31348, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138865) =
      [(31346, 2), (31347, 2), (31348, 2)])

/-- Fully split scalar CSR row 138866, above 367883. -/
theorem row_138866 : ordinaryPi (FullData.A.row (138866 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 367883) := ⟨Elkies28.K28Q034.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138866 : Fin 149155) 367883
    Elkies28.K28Q034.datum335.translatedRoot Elkies28.K28Q034.datum336.translatedRoot Elkies28.K28Q034.datum337.translatedRoot
    Elkies28.K28Q034.datum335.exponent Elkies28.K28Q034.datum336.exponent Elkies28.K28Q034.datum337.exponent
    Elkies28.K28Q034.datum335.root Elkies28.K28Q034.datum336.root Elkies28.K28Q034.datum337.root
    31352 31353 31354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum335 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum335 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum336 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum336 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum337 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum337 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138866) =
      [(31352, 2), (31353, 2), (31354, 2)])

/-- Fully split scalar CSR row 138867, above 368021. -/
theorem row_138867 : ordinaryPi (FullData.A.row (138867 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 368021) := ⟨Elkies28.K28Q034.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138867 : Fin 149155) 368021
    Elkies28.K28Q034.datum340.translatedRoot Elkies28.K28Q034.datum341.translatedRoot Elkies28.K28Q034.datum342.translatedRoot
    Elkies28.K28Q034.datum340.exponent Elkies28.K28Q034.datum341.exponent Elkies28.K28Q034.datum342.exponent
    Elkies28.K28Q034.datum340.root Elkies28.K28Q034.datum341.root Elkies28.K28Q034.datum342.root
    31357 31358 31359
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum340 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum340 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31357, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum341 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum341 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum342 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum342 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31359, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138867) =
      [(31357, 2), (31358, 2), (31359, 2)])

/-- Fully split scalar CSR row 138868, above 368077. -/
theorem row_138868 : ordinaryPi (FullData.A.row (138868 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 368077) := ⟨Elkies28.K28Q034.datum346.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138868 : Fin 149155) 368077
    Elkies28.K28Q034.datum346.translatedRoot Elkies28.K28Q034.datum347.translatedRoot Elkies28.K28Q034.datum348.translatedRoot
    Elkies28.K28Q034.datum346.exponent Elkies28.K28Q034.datum347.exponent Elkies28.K28Q034.datum348.exponent
    Elkies28.K28Q034.datum346.root Elkies28.K28Q034.datum347.root Elkies28.K28Q034.datum348.root
    31363 31364 31365
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum346 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum346 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31363, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum347 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum347 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum348 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum348 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31365, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138868) =
      [(31363, 2), (31364, 2), (31365, 2)])

/-- Fully split scalar CSR row 138869, above 368089. -/
theorem row_138869 : ordinaryPi (FullData.A.row (138869 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 368089) := ⟨Elkies28.K28Q034.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138869 : Fin 149155) 368089
    Elkies28.K28Q034.datum350.translatedRoot Elkies28.K28Q034.datum351.translatedRoot Elkies28.K28Q034.datum352.translatedRoot
    Elkies28.K28Q034.datum350.exponent Elkies28.K28Q034.datum351.exponent Elkies28.K28Q034.datum352.exponent
    Elkies28.K28Q034.datum350.root Elkies28.K28Q034.datum351.root Elkies28.K28Q034.datum352.root
    31367 31368 31369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum350 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum350 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum351 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum351 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum352 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum352 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138869) =
      [(31367, 2), (31368, 2), (31369, 2)])

/-- Fully split scalar CSR row 138870, above 368149. -/
theorem row_138870 : ordinaryPi (FullData.A.row (138870 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 368149) := ⟨Elkies28.K28Q034.datum357.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138870 : Fin 149155) 368149
    Elkies28.K28Q034.datum357.translatedRoot Elkies28.K28Q034.datum358.translatedRoot Elkies28.K28Q034.datum359.translatedRoot
    Elkies28.K28Q034.datum357.exponent Elkies28.K28Q034.datum358.exponent Elkies28.K28Q034.datum359.exponent
    Elkies28.K28Q034.datum357.root Elkies28.K28Q034.datum358.root Elkies28.K28Q034.datum359.root
    31374 31375 31376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum357 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum357 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum358 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum358 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum359 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum359 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138870) =
      [(31374, 2), (31375, 2), (31376, 2)])

/-- Fully split scalar CSR row 138871, above 368279. -/
theorem row_138871 : ordinaryPi (FullData.A.row (138871 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 368279) := ⟨Elkies28.K28Q034.datum367.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138871 : Fin 149155) 368279
    Elkies28.K28Q034.datum367.translatedRoot Elkies28.K28Q034.datum368.translatedRoot Elkies28.K28Q034.datum369.translatedRoot
    Elkies28.K28Q034.datum367.exponent Elkies28.K28Q034.datum368.exponent Elkies28.K28Q034.datum369.exponent
    Elkies28.K28Q034.datum367.root Elkies28.K28Q034.datum368.root Elkies28.K28Q034.datum369.root
    31384 31385 31386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum367 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum367 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum368 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum368 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum369 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum369 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138871) =
      [(31384, 2), (31385, 2), (31386, 2)])

/-- Fully split scalar CSR row 138872, above 368453. -/
theorem row_138872 : ordinaryPi (FullData.A.row (138872 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 368453) := ⟨Elkies28.K28Q034.datum377.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138872 : Fin 149155) 368453
    Elkies28.K28Q034.datum377.translatedRoot Elkies28.K28Q034.datum378.translatedRoot Elkies28.K28Q034.datum379.translatedRoot
    Elkies28.K28Q034.datum377.exponent Elkies28.K28Q034.datum378.exponent Elkies28.K28Q034.datum379.exponent
    Elkies28.K28Q034.datum377.root Elkies28.K28Q034.datum378.root Elkies28.K28Q034.datum379.root
    31394 31395 31396
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum377 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum377 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31394, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum378 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum378 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum379 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum379 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum379 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum379 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum379 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31396, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138872) =
      [(31394, 2), (31395, 2), (31396, 2)])

/-- Fully split scalar CSR row 138873, above 368507. -/
theorem row_138873 : ordinaryPi (FullData.A.row (138873 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 368507) := ⟨Elkies28.K28Q034.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138873 : Fin 149155) 368507
    Elkies28.K28Q034.datum382.translatedRoot Elkies28.K28Q034.datum383.translatedRoot Elkies28.K28Q034.datum384.translatedRoot
    Elkies28.K28Q034.datum382.exponent Elkies28.K28Q034.datum383.exponent Elkies28.K28Q034.datum384.exponent
    Elkies28.K28Q034.datum382.root Elkies28.K28Q034.datum383.root Elkies28.K28Q034.datum384.root
    31399 31400 31401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum382 ∈ Elkies28.K28C156.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum382 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum383 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum383 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum384 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum384 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138873) =
      [(31399, 2), (31400, 2), (31401, 2)])

/-- Fully split scalar CSR row 138874, above 368737. -/
theorem row_138874 : ordinaryPi (FullData.A.row (138874 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 368737) := ⟨Elkies28.K28Q034.datum392.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138874 : Fin 149155) 368737
    Elkies28.K28Q034.datum392.translatedRoot Elkies28.K28Q034.datum393.translatedRoot Elkies28.K28Q034.datum394.translatedRoot
    Elkies28.K28Q034.datum392.exponent Elkies28.K28Q034.datum393.exponent Elkies28.K28Q034.datum394.exponent
    Elkies28.K28Q034.datum392.root Elkies28.K28Q034.datum393.root Elkies28.K28Q034.datum394.root
    31409 31410 31411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum392 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum392 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum393 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum393 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum394 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum394 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum394 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138874) =
      [(31409, 2), (31410, 2), (31411, 2)])

/-- Fully split scalar CSR row 138875, above 368833. -/
theorem row_138875 : ordinaryPi (FullData.A.row (138875 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 368833) := ⟨Elkies28.K28Q034.datum397.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138875 : Fin 149155) 368833
    Elkies28.K28Q034.datum397.translatedRoot Elkies28.K28Q034.datum398.translatedRoot Elkies28.K28Q034.datum399.translatedRoot
    Elkies28.K28Q034.datum397.exponent Elkies28.K28Q034.datum398.exponent Elkies28.K28Q034.datum399.exponent
    Elkies28.K28Q034.datum397.root Elkies28.K28Q034.datum398.root Elkies28.K28Q034.datum399.root
    31414 31415 31416
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum397 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum397 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum398 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum398 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum399 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum399 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31416, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138875) =
      [(31414, 2), (31415, 2), (31416, 2)])

/-- Fully split scalar CSR row 138876, above 369007. -/
theorem row_138876 : ordinaryPi (FullData.A.row (138876 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369007) := ⟨Elkies28.K28Q035.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138876 : Fin 149155) 369007
    Elkies28.K28Q035.datum003.translatedRoot Elkies28.K28Q035.datum004.translatedRoot Elkies28.K28Q035.datum005.translatedRoot
    Elkies28.K28Q035.datum003.exponent Elkies28.K28Q035.datum004.exponent Elkies28.K28Q035.datum005.exponent
    Elkies28.K28Q035.datum003.root Elkies28.K28Q035.datum004.root Elkies28.K28Q035.datum005.root
    31420 31421 31422
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum003 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum003 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum004 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum004 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum005 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum005 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31422, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138876) =
      [(31420, 2), (31421, 2), (31422, 2)])

/-- Fully split scalar CSR row 138877, above 369071. -/
theorem row_138877 : ordinaryPi (FullData.A.row (138877 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369071) := ⟨Elkies28.K28Q035.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138877 : Fin 149155) 369071
    Elkies28.K28Q035.datum009.translatedRoot Elkies28.K28Q035.datum010.translatedRoot Elkies28.K28Q035.datum011.translatedRoot
    Elkies28.K28Q035.datum009.exponent Elkies28.K28Q035.datum010.exponent Elkies28.K28Q035.datum011.exponent
    Elkies28.K28Q035.datum009.root Elkies28.K28Q035.datum010.root Elkies28.K28Q035.datum011.root
    31426 31427 31428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum009 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum009 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum010 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum010 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum011 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum011 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138877) =
      [(31426, 2), (31427, 2), (31428, 2)])

/-- Fully split scalar CSR row 138878, above 369077. -/
theorem row_138878 : ordinaryPi (FullData.A.row (138878 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369077) := ⟨Elkies28.K28Q035.datum012.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138878 : Fin 149155) 369077
    Elkies28.K28Q035.datum012.translatedRoot Elkies28.K28Q035.datum013.translatedRoot Elkies28.K28Q035.datum014.translatedRoot
    Elkies28.K28Q035.datum012.exponent Elkies28.K28Q035.datum013.exponent Elkies28.K28Q035.datum014.exponent
    Elkies28.K28Q035.datum012.root Elkies28.K28Q035.datum013.root Elkies28.K28Q035.datum014.root
    31429 31430 31431
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum012 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum012 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31429, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum013 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum013 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum014 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum014 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum014 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31431, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138878) =
      [(31429, 2), (31430, 2), (31431, 2)])

/-- Fully split scalar CSR row 138879, above 369293. -/
theorem row_138879 : ordinaryPi (FullData.A.row (138879 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369293) := ⟨Elkies28.K28Q035.datum023.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138879 : Fin 149155) 369293
    Elkies28.K28Q035.datum023.translatedRoot Elkies28.K28Q035.datum024.translatedRoot Elkies28.K28Q035.datum025.translatedRoot
    Elkies28.K28Q035.datum023.exponent Elkies28.K28Q035.datum024.exponent Elkies28.K28Q035.datum025.exponent
    Elkies28.K28Q035.datum023.root Elkies28.K28Q035.datum024.root Elkies28.K28Q035.datum025.root
    31440 31441 31442
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum023 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum023 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31440, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum024 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum024 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum024 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31441, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum025 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum025 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum025 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31442, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138879) =
      [(31440, 2), (31441, 2), (31442, 2)])

/-- Fully split scalar CSR row 138880, above 369487. -/
theorem row_138880 : ordinaryPi (FullData.A.row (138880 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369487) := ⟨Elkies28.K28Q035.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138880 : Fin 149155) 369487
    Elkies28.K28Q035.datum033.translatedRoot Elkies28.K28Q035.datum034.translatedRoot Elkies28.K28Q035.datum035.translatedRoot
    Elkies28.K28Q035.datum033.exponent Elkies28.K28Q035.datum034.exponent Elkies28.K28Q035.datum035.exponent
    Elkies28.K28Q035.datum033.root Elkies28.K28Q035.datum034.root Elkies28.K28Q035.datum035.root
    31450 31451 31452
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum033 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum033 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum033 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum034 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum034 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum034 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31451, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum035 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum035 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31452, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138880) =
      [(31450, 2), (31451, 2), (31452, 2)])

/-- Fully split scalar CSR row 138881, above 369581. -/
theorem row_138881 : ordinaryPi (FullData.A.row (138881 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369581) := ⟨Elkies28.K28Q035.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138881 : Fin 149155) 369581
    Elkies28.K28Q035.datum038.translatedRoot Elkies28.K28Q035.datum039.translatedRoot Elkies28.K28Q035.datum040.translatedRoot
    Elkies28.K28Q035.datum038.exponent Elkies28.K28Q035.datum039.exponent Elkies28.K28Q035.datum040.exponent
    Elkies28.K28Q035.datum038.root Elkies28.K28Q035.datum039.root Elkies28.K28Q035.datum040.root
    31455 31456 31457
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum038 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum038 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31455, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum039 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum039 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum040 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum040 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31457, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138881) =
      [(31455, 2), (31456, 2), (31457, 2)])

/-- Fully split scalar CSR row 138882, above 369709. -/
theorem row_138882 : ordinaryPi (FullData.A.row (138882 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369709) := ⟨Elkies28.K28Q035.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138882 : Fin 149155) 369709
    Elkies28.K28Q035.datum044.translatedRoot Elkies28.K28Q035.datum045.translatedRoot Elkies28.K28Q035.datum046.translatedRoot
    Elkies28.K28Q035.datum044.exponent Elkies28.K28Q035.datum045.exponent Elkies28.K28Q035.datum046.exponent
    Elkies28.K28Q035.datum044.root Elkies28.K28Q035.datum045.root Elkies28.K28Q035.datum046.root
    31461 31462 31463
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum044 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum044 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum044 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum045 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum045 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum045 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum046 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum046 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum046 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31463, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138882) =
      [(31461, 2), (31462, 2), (31463, 2)])

/-- Fully split scalar CSR row 138883, above 369731. -/
theorem row_138883 : ordinaryPi (FullData.A.row (138883 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369731) := ⟨Elkies28.K28Q035.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138883 : Fin 149155) 369731
    Elkies28.K28Q035.datum047.translatedRoot Elkies28.K28Q035.datum048.translatedRoot Elkies28.K28Q035.datum049.translatedRoot
    Elkies28.K28Q035.datum047.exponent Elkies28.K28Q035.datum048.exponent Elkies28.K28Q035.datum049.exponent
    Elkies28.K28Q035.datum047.root Elkies28.K28Q035.datum048.root Elkies28.K28Q035.datum049.root
    31464 31465 31466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum047 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum047 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum047 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum048 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum048 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum049 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum049 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138883) =
      [(31464, 2), (31465, 2), (31466, 2)])

/-- Fully split scalar CSR row 138884, above 369851. -/
theorem row_138884 : ordinaryPi (FullData.A.row (138884 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369851) := ⟨Elkies28.K28Q035.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138884 : Fin 149155) 369851
    Elkies28.K28Q035.datum054.translatedRoot Elkies28.K28Q035.datum055.translatedRoot Elkies28.K28Q035.datum056.translatedRoot
    Elkies28.K28Q035.datum054.exponent Elkies28.K28Q035.datum055.exponent Elkies28.K28Q035.datum056.exponent
    Elkies28.K28Q035.datum054.root Elkies28.K28Q035.datum055.root Elkies28.K28Q035.datum056.root
    31471 31472 31473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum054 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum054 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum055 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum055 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum056 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum056 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138884) =
      [(31471, 2), (31472, 2), (31473, 2)])

/-- Fully split scalar CSR row 138885, above 369877. -/
theorem row_138885 : ordinaryPi (FullData.A.row (138885 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369877) := ⟨Elkies28.K28Q035.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138885 : Fin 149155) 369877
    Elkies28.K28Q035.datum057.translatedRoot Elkies28.K28Q035.datum058.translatedRoot Elkies28.K28Q035.datum059.translatedRoot
    Elkies28.K28Q035.datum057.exponent Elkies28.K28Q035.datum058.exponent Elkies28.K28Q035.datum059.exponent
    Elkies28.K28Q035.datum057.root Elkies28.K28Q035.datum058.root Elkies28.K28Q035.datum059.root
    31474 31475 31476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum057 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum057 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum058 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum058 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum059 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum059 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum059 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138885) =
      [(31474, 2), (31475, 2), (31476, 2)])

/-- Fully split scalar CSR row 138886, above 369947. -/
theorem row_138886 : ordinaryPi (FullData.A.row (138886 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369947) := ⟨Elkies28.K28Q035.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138886 : Fin 149155) 369947
    Elkies28.K28Q035.datum061.translatedRoot Elkies28.K28Q035.datum062.translatedRoot Elkies28.K28Q035.datum063.translatedRoot
    Elkies28.K28Q035.datum061.exponent Elkies28.K28Q035.datum062.exponent Elkies28.K28Q035.datum063.exponent
    Elkies28.K28Q035.datum061.root Elkies28.K28Q035.datum062.root Elkies28.K28Q035.datum063.root
    31478 31479 31480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum061 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum061 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum061 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum062 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum062 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum062 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum063 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum063 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum063 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138886) =
      [(31478, 2), (31479, 2), (31480, 2)])

/-- Fully split scalar CSR row 138887, above 369991. -/
theorem row_138887 : ordinaryPi (FullData.A.row (138887 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 369991) := ⟨Elkies28.K28Q035.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138887 : Fin 149155) 369991
    Elkies28.K28Q035.datum068.translatedRoot Elkies28.K28Q035.datum069.translatedRoot Elkies28.K28Q035.datum070.translatedRoot
    Elkies28.K28Q035.datum068.exponent Elkies28.K28Q035.datum069.exponent Elkies28.K28Q035.datum070.exponent
    Elkies28.K28Q035.datum068.root Elkies28.K28Q035.datum069.root Elkies28.K28Q035.datum070.root
    31485 31486 31487
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum068 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum068 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum069 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum069 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31486, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum070 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum070 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31487, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138887) =
      [(31485, 2), (31486, 2), (31487, 2)])

/-- Fully split scalar CSR row 138888, above 370169. -/
theorem row_138888 : ordinaryPi (FullData.A.row (138888 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370169) := ⟨Elkies28.K28Q035.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138888 : Fin 149155) 370169
    Elkies28.K28Q035.datum083.translatedRoot Elkies28.K28Q035.datum084.translatedRoot Elkies28.K28Q035.datum085.translatedRoot
    Elkies28.K28Q035.datum083.exponent Elkies28.K28Q035.datum084.exponent Elkies28.K28Q035.datum085.exponent
    Elkies28.K28Q035.datum083.root Elkies28.K28Q035.datum084.root Elkies28.K28Q035.datum085.root
    31500 31501 31502
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum083 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum083 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum083 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum084 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum084 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum084 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31501, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum085 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum085 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum085 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31502, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138888) =
      [(31500, 2), (31501, 2), (31502, 2)])

/-- Fully split scalar CSR row 138889, above 370241. -/
theorem row_138889 : ordinaryPi (FullData.A.row (138889 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370241) := ⟨Elkies28.K28Q035.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138889 : Fin 149155) 370241
    Elkies28.K28Q035.datum088.translatedRoot Elkies28.K28Q035.datum089.translatedRoot Elkies28.K28Q035.datum090.translatedRoot
    Elkies28.K28Q035.datum088.exponent Elkies28.K28Q035.datum089.exponent Elkies28.K28Q035.datum090.exponent
    Elkies28.K28Q035.datum088.root Elkies28.K28Q035.datum089.root Elkies28.K28Q035.datum090.root
    31505 31506 31507
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum088 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum088 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31505, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum089 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum089 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31506, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum090 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum090 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31507, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138889) =
      [(31505, 2), (31506, 2), (31507, 2)])

/-- Fully split scalar CSR row 138890, above 370451. -/
theorem row_138890 : ordinaryPi (FullData.A.row (138890 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370451) := ⟨Elkies28.K28Q035.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138890 : Fin 149155) 370451
    Elkies28.K28Q035.datum100.translatedRoot Elkies28.K28Q035.datum101.translatedRoot Elkies28.K28Q035.datum102.translatedRoot
    Elkies28.K28Q035.datum100.exponent Elkies28.K28Q035.datum101.exponent Elkies28.K28Q035.datum102.exponent
    Elkies28.K28Q035.datum100.root Elkies28.K28Q035.datum101.root Elkies28.K28Q035.datum102.root
    31517 31518 31519
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum100 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum100 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum100 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31517, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum101 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum101 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum101 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum102 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum102 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum102 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31519, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138890) =
      [(31517, 2), (31518, 2), (31519, 2)])

/-- Fully split scalar CSR row 138891, above 370463. -/
theorem row_138891 : ordinaryPi (FullData.A.row (138891 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370463) := ⟨Elkies28.K28Q035.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138891 : Fin 149155) 370463
    Elkies28.K28Q035.datum103.translatedRoot Elkies28.K28Q035.datum104.translatedRoot Elkies28.K28Q035.datum105.translatedRoot
    Elkies28.K28Q035.datum103.exponent Elkies28.K28Q035.datum104.exponent Elkies28.K28Q035.datum105.exponent
    Elkies28.K28Q035.datum103.root Elkies28.K28Q035.datum104.root Elkies28.K28Q035.datum105.root
    31520 31521 31522
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum103 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum103 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum103 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31520, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum104 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum104 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum104 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31521, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum105 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum105 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum105 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31522, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138891) =
      [(31520, 2), (31521, 2), (31522, 2)])

/-- Fully split scalar CSR row 138892, above 370471. -/
theorem row_138892 : ordinaryPi (FullData.A.row (138892 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370471) := ⟨Elkies28.K28Q035.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138892 : Fin 149155) 370471
    Elkies28.K28Q035.datum106.translatedRoot Elkies28.K28Q035.datum107.translatedRoot Elkies28.K28Q035.datum108.translatedRoot
    Elkies28.K28Q035.datum106.exponent Elkies28.K28Q035.datum107.exponent Elkies28.K28Q035.datum108.exponent
    Elkies28.K28Q035.datum106.root Elkies28.K28Q035.datum107.root Elkies28.K28Q035.datum108.root
    31523 31524 31525
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum106 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum106 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum106 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31523, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum107 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum107 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum107 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31524, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum108 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum108 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum108 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31525, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138892) =
      [(31523, 2), (31524, 2), (31525, 2)])

/-- Fully split scalar CSR row 138893, above 370561. -/
theorem row_138893 : ordinaryPi (FullData.A.row (138893 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370561) := ⟨Elkies28.K28Q035.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138893 : Fin 149155) 370561
    Elkies28.K28Q035.datum114.translatedRoot Elkies28.K28Q035.datum115.translatedRoot Elkies28.K28Q035.datum116.translatedRoot
    Elkies28.K28Q035.datum114.exponent Elkies28.K28Q035.datum115.exponent Elkies28.K28Q035.datum116.exponent
    Elkies28.K28Q035.datum114.root Elkies28.K28Q035.datum115.root Elkies28.K28Q035.datum116.root
    31531 31532 31533
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum114 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum114 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum114 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31531, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum115 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum115 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum115 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31532, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum116 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum116 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum116 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31533, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138893) =
      [(31531, 2), (31532, 2), (31533, 2)])

/-- Fully split scalar CSR row 138894, above 370679. -/
theorem row_138894 : ordinaryPi (FullData.A.row (138894 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370679) := ⟨Elkies28.K28Q035.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138894 : Fin 149155) 370679
    Elkies28.K28Q035.datum124.translatedRoot Elkies28.K28Q035.datum125.translatedRoot Elkies28.K28Q035.datum126.translatedRoot
    Elkies28.K28Q035.datum124.exponent Elkies28.K28Q035.datum125.exponent Elkies28.K28Q035.datum126.exponent
    Elkies28.K28Q035.datum124.root Elkies28.K28Q035.datum125.root Elkies28.K28Q035.datum126.root
    31541 31542 31543
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum124 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum124 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31541, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum125 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum125 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31542, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum126 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum126 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum126 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31543, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138894) =
      [(31541, 2), (31542, 2), (31543, 2)])

/-- Fully split scalar CSR row 138895, above 370693. -/
theorem row_138895 : ordinaryPi (FullData.A.row (138895 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370693) := ⟨Elkies28.K28Q035.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138895 : Fin 149155) 370693
    Elkies28.K28Q035.datum127.translatedRoot Elkies28.K28Q035.datum128.translatedRoot Elkies28.K28Q035.datum129.translatedRoot
    Elkies28.K28Q035.datum127.exponent Elkies28.K28Q035.datum128.exponent Elkies28.K28Q035.datum129.exponent
    Elkies28.K28Q035.datum127.root Elkies28.K28Q035.datum128.root Elkies28.K28Q035.datum129.root
    31544 31545 31546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum127 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum127 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum128 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum128 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum129 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum129 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138895) =
      [(31544, 2), (31545, 2), (31546, 2)])

/-- Fully split scalar CSR row 138896, above 370793. -/
theorem row_138896 : ordinaryPi (FullData.A.row (138896 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370793) := ⟨Elkies28.K28Q035.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138896 : Fin 149155) 370793
    Elkies28.K28Q035.datum132.translatedRoot Elkies28.K28Q035.datum133.translatedRoot Elkies28.K28Q035.datum134.translatedRoot
    Elkies28.K28Q035.datum132.exponent Elkies28.K28Q035.datum133.exponent Elkies28.K28Q035.datum134.exponent
    Elkies28.K28Q035.datum132.root Elkies28.K28Q035.datum133.root Elkies28.K28Q035.datum134.root
    31549 31550 31551
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum132 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum132 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum132 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31549, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum133 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum133 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum133 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31550, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum134 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum134 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum134 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31551, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138896) =
      [(31549, 2), (31550, 2), (31551, 2)])

/-- Fully split scalar CSR row 138897, above 370883. -/
theorem row_138897 : ordinaryPi (FullData.A.row (138897 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 370883) := ⟨Elkies28.K28Q035.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138897 : Fin 149155) 370883
    Elkies28.K28Q035.datum140.translatedRoot Elkies28.K28Q035.datum141.translatedRoot Elkies28.K28Q035.datum142.translatedRoot
    Elkies28.K28Q035.datum140.exponent Elkies28.K28Q035.datum141.exponent Elkies28.K28Q035.datum142.exponent
    Elkies28.K28Q035.datum140.root Elkies28.K28Q035.datum141.root Elkies28.K28Q035.datum142.root
    31557 31558 31559
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum140 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum140 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31557, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum141 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum141 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum141 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum142 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum142 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum142 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31559, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138897) =
      [(31557, 2), (31558, 2), (31559, 2)])

/-- Fully split scalar CSR row 138898, above 371057. -/
theorem row_138898 : ordinaryPi (FullData.A.row (138898 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371057) := ⟨Elkies28.K28Q035.datum147.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138898 : Fin 149155) 371057
    Elkies28.K28Q035.datum147.translatedRoot Elkies28.K28Q035.datum148.translatedRoot Elkies28.K28Q035.datum149.translatedRoot
    Elkies28.K28Q035.datum147.exponent Elkies28.K28Q035.datum148.exponent Elkies28.K28Q035.datum149.exponent
    Elkies28.K28Q035.datum147.root Elkies28.K28Q035.datum148.root Elkies28.K28Q035.datum149.root
    31564 31565 31566
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum147 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum147 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31564, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum148 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum148 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31565, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum149 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum149 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31566, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138898) =
      [(31564, 2), (31565, 2), (31566, 2)])

/-- Fully split scalar CSR row 138899, above 371087. -/
theorem row_138899 : ordinaryPi (FullData.A.row (138899 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371087) := ⟨Elkies28.K28Q035.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138899 : Fin 149155) 371087
    Elkies28.K28Q035.datum152.translatedRoot Elkies28.K28Q035.datum153.translatedRoot Elkies28.K28Q035.datum154.translatedRoot
    Elkies28.K28Q035.datum152.exponent Elkies28.K28Q035.datum153.exponent Elkies28.K28Q035.datum154.exponent
    Elkies28.K28Q035.datum152.root Elkies28.K28Q035.datum153.root Elkies28.K28Q035.datum154.root
    31569 31570 31571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum152 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum152 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum153 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum153 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum154 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum154 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138899) =
      [(31569, 2), (31570, 2), (31571, 2)])

/-- Fully split scalar CSR row 138900, above 371249. -/
theorem row_138900 : ordinaryPi (FullData.A.row (138900 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371249) := ⟨Elkies28.K28Q035.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138900 : Fin 149155) 371249
    Elkies28.K28Q035.datum161.translatedRoot Elkies28.K28Q035.datum162.translatedRoot Elkies28.K28Q035.datum163.translatedRoot
    Elkies28.K28Q035.datum161.exponent Elkies28.K28Q035.datum162.exponent Elkies28.K28Q035.datum163.exponent
    Elkies28.K28Q035.datum161.root Elkies28.K28Q035.datum162.root Elkies28.K28Q035.datum163.root
    31578 31579 31580
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum161 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum161 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum162 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum162 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31579, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum163 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum163 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum163 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31580, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138900) =
      [(31578, 2), (31579, 2), (31580, 2)])

/-- Fully split scalar CSR row 138901, above 371447. -/
theorem row_138901 : ordinaryPi (FullData.A.row (138901 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371447) := ⟨Elkies28.K28Q035.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138901 : Fin 149155) 371447
    Elkies28.K28Q035.datum173.translatedRoot Elkies28.K28Q035.datum174.translatedRoot Elkies28.K28Q035.datum175.translatedRoot
    Elkies28.K28Q035.datum173.exponent Elkies28.K28Q035.datum174.exponent Elkies28.K28Q035.datum175.exponent
    Elkies28.K28Q035.datum173.root Elkies28.K28Q035.datum174.root Elkies28.K28Q035.datum175.root
    31590 31591 31592
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum173 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum173 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31590, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum174 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum174 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum175 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum175 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum175 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31592, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138901) =
      [(31590, 2), (31591, 2), (31592, 2)])

/-- Fully split scalar CSR row 138902, above 371453. -/
theorem row_138902 : ordinaryPi (FullData.A.row (138902 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371453) := ⟨Elkies28.K28Q035.datum176.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138902 : Fin 149155) 371453
    Elkies28.K28Q035.datum176.translatedRoot Elkies28.K28Q035.datum177.translatedRoot Elkies28.K28Q035.datum178.translatedRoot
    Elkies28.K28Q035.datum176.exponent Elkies28.K28Q035.datum177.exponent Elkies28.K28Q035.datum178.exponent
    Elkies28.K28Q035.datum176.root Elkies28.K28Q035.datum177.root Elkies28.K28Q035.datum178.root
    31593 31594 31595
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum176 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum176 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum176 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31593, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum177 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum177 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum177 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31594, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31595, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138902) =
      [(31593, 2), (31594, 2), (31595, 2)])

/-- Fully split scalar CSR row 138903, above 371471. -/
theorem row_138903 : ordinaryPi (FullData.A.row (138903 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371471) := ⟨Elkies28.K28Q035.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138903 : Fin 149155) 371471
    Elkies28.K28Q035.datum179.translatedRoot Elkies28.K28Q035.datum180.translatedRoot Elkies28.K28Q035.datum181.translatedRoot
    Elkies28.K28Q035.datum179.exponent Elkies28.K28Q035.datum180.exponent Elkies28.K28Q035.datum181.exponent
    Elkies28.K28Q035.datum179.root Elkies28.K28Q035.datum180.root Elkies28.K28Q035.datum181.root
    31596 31597 31598
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum179 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum179 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31596, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum180 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum180 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum181 ∈ Elkies28.K28C157.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum181 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31598, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138903) =
      [(31596, 2), (31597, 2), (31598, 2)])

/-- Fully split scalar CSR row 138904, above 371509. -/
theorem row_138904 : ordinaryPi (FullData.A.row (138904 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371509) := ⟨Elkies28.K28Q035.datum183.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138904 : Fin 149155) 371509
    Elkies28.K28Q035.datum183.translatedRoot Elkies28.K28Q035.datum184.translatedRoot Elkies28.K28Q035.datum185.translatedRoot
    Elkies28.K28Q035.datum183.exponent Elkies28.K28Q035.datum184.exponent Elkies28.K28Q035.datum185.exponent
    Elkies28.K28Q035.datum183.root Elkies28.K28Q035.datum184.root Elkies28.K28Q035.datum185.root
    31600 31601 31602
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum183 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum183 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31600, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum184 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum184 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum184 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31601, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum185 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum185 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum185 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31602, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138904) =
      [(31600, 2), (31601, 2), (31602, 2)])

/-- Fully split scalar CSR row 138905, above 371633. -/
theorem row_138905 : ordinaryPi (FullData.A.row (138905 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371633) := ⟨Elkies28.K28Q035.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138905 : Fin 149155) 371633
    Elkies28.K28Q035.datum192.translatedRoot Elkies28.K28Q035.datum193.translatedRoot Elkies28.K28Q035.datum194.translatedRoot
    Elkies28.K28Q035.datum192.exponent Elkies28.K28Q035.datum193.exponent Elkies28.K28Q035.datum194.exponent
    Elkies28.K28Q035.datum192.root Elkies28.K28Q035.datum193.root Elkies28.K28Q035.datum194.root
    31609 31610 31611
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum192 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum192 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum193 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum193 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31610, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum194 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum194 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31611, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138905) =
      [(31609, 2), (31610, 2), (31611, 2)])

/-- Fully split scalar CSR row 138906, above 371663. -/
theorem row_138906 : ordinaryPi (FullData.A.row (138906 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371663) := ⟨Elkies28.K28Q035.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138906 : Fin 149155) 371663
    Elkies28.K28Q035.datum196.translatedRoot Elkies28.K28Q035.datum197.translatedRoot Elkies28.K28Q035.datum198.translatedRoot
    Elkies28.K28Q035.datum196.exponent Elkies28.K28Q035.datum197.exponent Elkies28.K28Q035.datum198.exponent
    Elkies28.K28Q035.datum196.root Elkies28.K28Q035.datum197.root Elkies28.K28Q035.datum198.root
    31613 31614 31615
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum196 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum196 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum196 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31613, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum197 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum197 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31614, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum198 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum198 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31615, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138906) =
      [(31613, 2), (31614, 2), (31615, 2)])

/-- Fully split scalar CSR row 138907, above 371779. -/
theorem row_138907 : ordinaryPi (FullData.A.row (138907 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371779) := ⟨Elkies28.K28Q035.datum200.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138907 : Fin 149155) 371779
    Elkies28.K28Q035.datum200.translatedRoot Elkies28.K28Q035.datum201.translatedRoot Elkies28.K28Q035.datum202.translatedRoot
    Elkies28.K28Q035.datum200.exponent Elkies28.K28Q035.datum201.exponent Elkies28.K28Q035.datum202.exponent
    Elkies28.K28Q035.datum200.root Elkies28.K28Q035.datum201.root Elkies28.K28Q035.datum202.root
    31617 31618 31619
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum200 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum200 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum200 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum200 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum200 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31617, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum201 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum201 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum201 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31618, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum202 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum202 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31619, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138907) =
      [(31617, 2), (31618, 2), (31619, 2)])

/-- Fully split scalar CSR row 138908, above 371837. -/
theorem row_138908 : ordinaryPi (FullData.A.row (138908 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371837) := ⟨Elkies28.K28Q035.datum205.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138908 : Fin 149155) 371837
    Elkies28.K28Q035.datum205.translatedRoot Elkies28.K28Q035.datum206.translatedRoot Elkies28.K28Q035.datum207.translatedRoot
    Elkies28.K28Q035.datum205.exponent Elkies28.K28Q035.datum206.exponent Elkies28.K28Q035.datum207.exponent
    Elkies28.K28Q035.datum205.root Elkies28.K28Q035.datum206.root Elkies28.K28Q035.datum207.root
    31622 31623 31624
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum205 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum205 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum205 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum206 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum206 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31623, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum207 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum207 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31624, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138908) =
      [(31622, 2), (31623, 2), (31624, 2)])

/-- Fully split scalar CSR row 138909, above 371873. -/
theorem row_138909 : ordinaryPi (FullData.A.row (138909 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371873) := ⟨Elkies28.K28Q035.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138909 : Fin 149155) 371873
    Elkies28.K28Q035.datum210.translatedRoot Elkies28.K28Q035.datum211.translatedRoot Elkies28.K28Q035.datum212.translatedRoot
    Elkies28.K28Q035.datum210.exponent Elkies28.K28Q035.datum211.exponent Elkies28.K28Q035.datum212.exponent
    Elkies28.K28Q035.datum210.root Elkies28.K28Q035.datum211.root Elkies28.K28Q035.datum212.root
    31627 31628 31629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum210 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum210 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum211 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum211 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum212 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum212 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138909) =
      [(31627, 2), (31628, 2), (31629, 2)])

/-- Fully split scalar CSR row 138910, above 371929. -/
theorem row_138910 : ordinaryPi (FullData.A.row (138910 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371929) := ⟨Elkies28.K28Q035.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138910 : Fin 149155) 371929
    Elkies28.K28Q035.datum213.translatedRoot Elkies28.K28Q035.datum214.translatedRoot Elkies28.K28Q035.datum215.translatedRoot
    Elkies28.K28Q035.datum213.exponent Elkies28.K28Q035.datum214.exponent Elkies28.K28Q035.datum215.exponent
    Elkies28.K28Q035.datum213.root Elkies28.K28Q035.datum214.root Elkies28.K28Q035.datum215.root
    31630 31631 31632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum213 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum213 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum214 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum214 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum215 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum215 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138910) =
      [(31630, 2), (31631, 2), (31632, 2)])

/-- Fully split scalar CSR row 138911, above 371941. -/
theorem row_138911 : ordinaryPi (FullData.A.row (138911 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 371941) := ⟨Elkies28.K28Q035.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138911 : Fin 149155) 371941
    Elkies28.K28Q035.datum217.translatedRoot Elkies28.K28Q035.datum218.translatedRoot Elkies28.K28Q035.datum219.translatedRoot
    Elkies28.K28Q035.datum217.exponent Elkies28.K28Q035.datum218.exponent Elkies28.K28Q035.datum219.exponent
    Elkies28.K28Q035.datum217.root Elkies28.K28Q035.datum218.root Elkies28.K28Q035.datum219.root
    31634 31635 31636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum217 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum217 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum217 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum218 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum218 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum219 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum219 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138911) =
      [(31634, 2), (31635, 2), (31636, 2)])

/-- Fully split scalar CSR row 138912, above 372037. -/
theorem row_138912 : ordinaryPi (FullData.A.row (138912 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372037) := ⟨Elkies28.K28Q035.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138912 : Fin 149155) 372037
    Elkies28.K28Q035.datum224.translatedRoot Elkies28.K28Q035.datum225.translatedRoot Elkies28.K28Q035.datum226.translatedRoot
    Elkies28.K28Q035.datum224.exponent Elkies28.K28Q035.datum225.exponent Elkies28.K28Q035.datum226.exponent
    Elkies28.K28Q035.datum224.root Elkies28.K28Q035.datum225.root Elkies28.K28Q035.datum226.root
    31641 31642 31643
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum224 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum224 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31641, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum225 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum225 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31642, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum226 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum226 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31643, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138912) =
      [(31641, 2), (31642, 2), (31643, 2)])

/-- Fully split scalar CSR row 138913, above 372149. -/
theorem row_138913 : ordinaryPi (FullData.A.row (138913 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372149) := ⟨Elkies28.K28Q035.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138913 : Fin 149155) 372149
    Elkies28.K28Q035.datum233.translatedRoot Elkies28.K28Q035.datum234.translatedRoot Elkies28.K28Q035.datum235.translatedRoot
    Elkies28.K28Q035.datum233.exponent Elkies28.K28Q035.datum234.exponent Elkies28.K28Q035.datum235.exponent
    Elkies28.K28Q035.datum233.root Elkies28.K28Q035.datum234.root Elkies28.K28Q035.datum235.root
    31650 31651 31652
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum233 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum233 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31650, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum234 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum234 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31651, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum235 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum235 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31652, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138913) =
      [(31650, 2), (31651, 2), (31652, 2)])

/-- Fully split scalar CSR row 138914, above 372173. -/
theorem row_138914 : ordinaryPi (FullData.A.row (138914 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372173) := ⟨Elkies28.K28Q035.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138914 : Fin 149155) 372173
    Elkies28.K28Q035.datum236.translatedRoot Elkies28.K28Q035.datum237.translatedRoot Elkies28.K28Q035.datum238.translatedRoot
    Elkies28.K28Q035.datum236.exponent Elkies28.K28Q035.datum237.exponent Elkies28.K28Q035.datum238.exponent
    Elkies28.K28Q035.datum236.root Elkies28.K28Q035.datum237.root Elkies28.K28Q035.datum238.root
    31653 31654 31655
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum236 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum236 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum236 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum237 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum237 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum237 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31654, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum238 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum238 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum238 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31655, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138914) =
      [(31653, 2), (31654, 2), (31655, 2)])

/-- Fully split scalar CSR row 138915, above 372263. -/
theorem row_138915 : ordinaryPi (FullData.A.row (138915 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372263) := ⟨Elkies28.K28Q035.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138915 : Fin 149155) 372263
    Elkies28.K28Q035.datum242.translatedRoot Elkies28.K28Q035.datum243.translatedRoot Elkies28.K28Q035.datum244.translatedRoot
    Elkies28.K28Q035.datum242.exponent Elkies28.K28Q035.datum243.exponent Elkies28.K28Q035.datum244.exponent
    Elkies28.K28Q035.datum242.root Elkies28.K28Q035.datum243.root Elkies28.K28Q035.datum244.root
    31659 31660 31661
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum242 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum242 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31659, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum243 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum243 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum244 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum244 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31661, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138915) =
      [(31659, 2), (31660, 2), (31661, 2)])

/-- Fully split scalar CSR row 138916, above 372401. -/
theorem row_138916 : ordinaryPi (FullData.A.row (138916 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372401) := ⟨Elkies28.K28Q035.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138916 : Fin 149155) 372401
    Elkies28.K28Q035.datum251.translatedRoot Elkies28.K28Q035.datum252.translatedRoot Elkies28.K28Q035.datum253.translatedRoot
    Elkies28.K28Q035.datum251.exponent Elkies28.K28Q035.datum252.exponent Elkies28.K28Q035.datum253.exponent
    Elkies28.K28Q035.datum251.root Elkies28.K28Q035.datum252.root Elkies28.K28Q035.datum253.root
    31668 31669 31670
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum251 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum251 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31668, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum252 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum252 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum253 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum253 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31670, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138916) =
      [(31668, 2), (31669, 2), (31670, 2)])

/-- Fully split scalar CSR row 138917, above 372443. -/
theorem row_138917 : ordinaryPi (FullData.A.row (138917 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372443) := ⟨Elkies28.K28Q035.datum255.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138917 : Fin 149155) 372443
    Elkies28.K28Q035.datum255.translatedRoot Elkies28.K28Q035.datum256.translatedRoot Elkies28.K28Q035.datum257.translatedRoot
    Elkies28.K28Q035.datum255.exponent Elkies28.K28Q035.datum256.exponent Elkies28.K28Q035.datum257.exponent
    Elkies28.K28Q035.datum255.root Elkies28.K28Q035.datum256.root Elkies28.K28Q035.datum257.root
    31672 31673 31674
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum255 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum255 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31672, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum256 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum256 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum257 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum257 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum257 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum257 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum257 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31674, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138917) =
      [(31672, 2), (31673, 2), (31674, 2)])

/-- Fully split scalar CSR row 138918, above 372637. -/
theorem row_138918 : ordinaryPi (FullData.A.row (138918 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372637) := ⟨Elkies28.K28Q035.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138918 : Fin 149155) 372637
    Elkies28.K28Q035.datum266.translatedRoot Elkies28.K28Q035.datum267.translatedRoot Elkies28.K28Q035.datum268.translatedRoot
    Elkies28.K28Q035.datum266.exponent Elkies28.K28Q035.datum267.exponent Elkies28.K28Q035.datum268.exponent
    Elkies28.K28Q035.datum266.root Elkies28.K28Q035.datum267.root Elkies28.K28Q035.datum268.root
    31683 31684 31685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum266 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum266 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum267 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum267 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum267 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum268 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum268 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum268 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138918) =
      [(31683, 2), (31684, 2), (31685, 2)])

/-- Fully split scalar CSR row 138919, above 372689. -/
theorem row_138919 : ordinaryPi (FullData.A.row (138919 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372689) := ⟨Elkies28.K28Q035.datum272.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138919 : Fin 149155) 372689
    Elkies28.K28Q035.datum272.translatedRoot Elkies28.K28Q035.datum273.translatedRoot Elkies28.K28Q035.datum274.translatedRoot
    Elkies28.K28Q035.datum272.exponent Elkies28.K28Q035.datum273.exponent Elkies28.K28Q035.datum274.exponent
    Elkies28.K28Q035.datum272.root Elkies28.K28Q035.datum273.root Elkies28.K28Q035.datum274.root
    31689 31690 31691
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum272 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum272 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum272 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum272 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum272 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31689, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum273 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum273 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31690, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum274 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum274 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31691, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138919) =
      [(31689, 2), (31690, 2), (31691, 2)])

/-- Fully split scalar CSR row 138920, above 372763. -/
theorem row_138920 : ordinaryPi (FullData.A.row (138920 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372763) := ⟨Elkies28.K28Q035.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138920 : Fin 149155) 372763
    Elkies28.K28Q035.datum279.translatedRoot Elkies28.K28Q035.datum280.translatedRoot Elkies28.K28Q035.datum281.translatedRoot
    Elkies28.K28Q035.datum279.exponent Elkies28.K28Q035.datum280.exponent Elkies28.K28Q035.datum281.exponent
    Elkies28.K28Q035.datum279.root Elkies28.K28Q035.datum280.root Elkies28.K28Q035.datum281.root
    31696 31697 31698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum279 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum279 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum280 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum280 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum280 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum281 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum281 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum281 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138920) =
      [(31696, 2), (31697, 2), (31698, 2)])

/-- Fully split scalar CSR row 138921, above 372971. -/
theorem row_138921 : ordinaryPi (FullData.A.row (138921 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 372971) := ⟨Elkies28.K28Q035.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138921 : Fin 149155) 372971
    Elkies28.K28Q035.datum292.translatedRoot Elkies28.K28Q035.datum293.translatedRoot Elkies28.K28Q035.datum294.translatedRoot
    Elkies28.K28Q035.datum292.exponent Elkies28.K28Q035.datum293.exponent Elkies28.K28Q035.datum294.exponent
    Elkies28.K28Q035.datum292.root Elkies28.K28Q035.datum293.root Elkies28.K28Q035.datum294.root
    31709 31710 31711
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum292 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum292 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum293 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum293 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31710, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum294 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum294 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31711, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138921) =
      [(31709, 2), (31710, 2), (31711, 2)])

/-- Fully split scalar CSR row 138922, above 373003. -/
theorem row_138922 : ordinaryPi (FullData.A.row (138922 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373003) := ⟨Elkies28.K28Q035.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138922 : Fin 149155) 373003
    Elkies28.K28Q035.datum296.translatedRoot Elkies28.K28Q035.datum297.translatedRoot Elkies28.K28Q035.datum298.translatedRoot
    Elkies28.K28Q035.datum296.exponent Elkies28.K28Q035.datum297.exponent Elkies28.K28Q035.datum298.exponent
    Elkies28.K28Q035.datum296.root Elkies28.K28Q035.datum297.root Elkies28.K28Q035.datum298.root
    31713 31714 31715
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum296 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum296 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum296 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum297 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum297 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum297 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31714, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum298 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum298 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum298 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31715, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138922) =
      [(31713, 2), (31714, 2), (31715, 2)])

/-- Fully split scalar CSR row 138923, above 373007. -/
theorem row_138923 : ordinaryPi (FullData.A.row (138923 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373007) := ⟨Elkies28.K28Q035.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138923 : Fin 149155) 373007
    Elkies28.K28Q035.datum299.translatedRoot Elkies28.K28Q035.datum300.translatedRoot Elkies28.K28Q035.datum301.translatedRoot
    Elkies28.K28Q035.datum299.exponent Elkies28.K28Q035.datum300.exponent Elkies28.K28Q035.datum301.exponent
    Elkies28.K28Q035.datum299.root Elkies28.K28Q035.datum300.root Elkies28.K28Q035.datum301.root
    31716 31717 31718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum299 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum299 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum300 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum300 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum300 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum301 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum301 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138923) =
      [(31716, 2), (31717, 2), (31718, 2)])

/-- Fully split scalar CSR row 138924, above 373049. -/
theorem row_138924 : ordinaryPi (FullData.A.row (138924 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373049) := ⟨Elkies28.K28Q035.datum303.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138924 : Fin 149155) 373049
    Elkies28.K28Q035.datum303.translatedRoot Elkies28.K28Q035.datum304.translatedRoot Elkies28.K28Q035.datum305.translatedRoot
    Elkies28.K28Q035.datum303.exponent Elkies28.K28Q035.datum304.exponent Elkies28.K28Q035.datum305.exponent
    Elkies28.K28Q035.datum303.root Elkies28.K28Q035.datum304.root Elkies28.K28Q035.datum305.root
    31720 31721 31722
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum303 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum303 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31720, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum304 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum304 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31721, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum305 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum305 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31722, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138924) =
      [(31720, 2), (31721, 2), (31722, 2)])

/-- Fully split scalar CSR row 138925, above 373073. -/
theorem row_138925 : ordinaryPi (FullData.A.row (138925 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373073) := ⟨Elkies28.K28Q035.datum307.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138925 : Fin 149155) 373073
    Elkies28.K28Q035.datum307.translatedRoot Elkies28.K28Q035.datum308.translatedRoot Elkies28.K28Q035.datum309.translatedRoot
    Elkies28.K28Q035.datum307.exponent Elkies28.K28Q035.datum308.exponent Elkies28.K28Q035.datum309.exponent
    Elkies28.K28Q035.datum307.root Elkies28.K28Q035.datum308.root Elkies28.K28Q035.datum309.root
    31724 31725 31726
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum307 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum307 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum307 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum308 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum308 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum308 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum309 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum309 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum309 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31726, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138925) =
      [(31724, 2), (31725, 2), (31726, 2)])

/-- Fully split scalar CSR row 138926, above 373151. -/
theorem row_138926 : ordinaryPi (FullData.A.row (138926 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373151) := ⟨Elkies28.K28Q035.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138926 : Fin 149155) 373151
    Elkies28.K28Q035.datum311.translatedRoot Elkies28.K28Q035.datum312.translatedRoot Elkies28.K28Q035.datum313.translatedRoot
    Elkies28.K28Q035.datum311.exponent Elkies28.K28Q035.datum312.exponent Elkies28.K28Q035.datum313.exponent
    Elkies28.K28Q035.datum311.root Elkies28.K28Q035.datum312.root Elkies28.K28Q035.datum313.root
    31728 31729 31730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum311 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum311 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum312 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum312 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum313 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum313 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138926) =
      [(31728, 2), (31729, 2), (31730, 2)])

/-- Fully split scalar CSR row 138927, above 373187. -/
theorem row_138927 : ordinaryPi (FullData.A.row (138927 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373187) := ⟨Elkies28.K28Q035.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138927 : Fin 149155) 373187
    Elkies28.K28Q035.datum317.translatedRoot Elkies28.K28Q035.datum318.translatedRoot Elkies28.K28Q035.datum319.translatedRoot
    Elkies28.K28Q035.datum317.exponent Elkies28.K28Q035.datum318.exponent Elkies28.K28Q035.datum319.exponent
    Elkies28.K28Q035.datum317.root Elkies28.K28Q035.datum318.root Elkies28.K28Q035.datum319.root
    31734 31735 31736
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum317 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum317 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31734, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum318 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum318 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum319 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum319 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31736, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138927) =
      [(31734, 2), (31735, 2), (31736, 2)])

/-- Fully split scalar CSR row 138928, above 373199. -/
theorem row_138928 : ordinaryPi (FullData.A.row (138928 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373199) := ⟨Elkies28.K28Q035.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138928 : Fin 149155) 373199
    Elkies28.K28Q035.datum320.translatedRoot Elkies28.K28Q035.datum321.translatedRoot Elkies28.K28Q035.datum322.translatedRoot
    Elkies28.K28Q035.datum320.exponent Elkies28.K28Q035.datum321.exponent Elkies28.K28Q035.datum322.exponent
    Elkies28.K28Q035.datum320.root Elkies28.K28Q035.datum321.root Elkies28.K28Q035.datum322.root
    31737 31738 31739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum320 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum320 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum320 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum321 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum321 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum322 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum322 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138928) =
      [(31737, 2), (31738, 2), (31739, 2)])

/-- Fully split scalar CSR row 138929, above 373207. -/
theorem row_138929 : ordinaryPi (FullData.A.row (138929 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373207) := ⟨Elkies28.K28Q035.datum323.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138929 : Fin 149155) 373207
    Elkies28.K28Q035.datum323.translatedRoot Elkies28.K28Q035.datum324.translatedRoot Elkies28.K28Q035.datum325.translatedRoot
    Elkies28.K28Q035.datum323.exponent Elkies28.K28Q035.datum324.exponent Elkies28.K28Q035.datum325.exponent
    Elkies28.K28Q035.datum323.root Elkies28.K28Q035.datum324.root Elkies28.K28Q035.datum325.root
    31740 31741 31742
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum323 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum323 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31740, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum324 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum324 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum325 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum325 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum325 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31742, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138929) =
      [(31740, 2), (31741, 2), (31742, 2)])

/-- Fully split scalar CSR row 138930, above 373273. -/
theorem row_138930 : ordinaryPi (FullData.A.row (138930 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373273) := ⟨Elkies28.K28Q035.datum329.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138930 : Fin 149155) 373273
    Elkies28.K28Q035.datum329.translatedRoot Elkies28.K28Q035.datum330.translatedRoot Elkies28.K28Q035.datum331.translatedRoot
    Elkies28.K28Q035.datum329.exponent Elkies28.K28Q035.datum330.exponent Elkies28.K28Q035.datum331.exponent
    Elkies28.K28Q035.datum329.root Elkies28.K28Q035.datum330.root Elkies28.K28Q035.datum331.root
    31746 31747 31748
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum329 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum329 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31746, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum330 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum330 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum331 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum331 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31748, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138930) =
      [(31746, 2), (31747, 2), (31748, 2)])

/-- Fully split scalar CSR row 138931, above 373349. -/
theorem row_138931 : ordinaryPi (FullData.A.row (138931 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373349) := ⟨Elkies28.K28Q035.datum335.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138931 : Fin 149155) 373349
    Elkies28.K28Q035.datum335.translatedRoot Elkies28.K28Q035.datum336.translatedRoot Elkies28.K28Q035.datum337.translatedRoot
    Elkies28.K28Q035.datum335.exponent Elkies28.K28Q035.datum336.exponent Elkies28.K28Q035.datum337.exponent
    Elkies28.K28Q035.datum335.root Elkies28.K28Q035.datum336.root Elkies28.K28Q035.datum337.root
    31752 31753 31754
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum335 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum335 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31752, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum336 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum336 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum337 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum337 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31754, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138931) =
      [(31752, 2), (31753, 2), (31754, 2)])

/-- Fully split scalar CSR row 138932, above 373393. -/
theorem row_138932 : ordinaryPi (FullData.A.row (138932 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373393) := ⟨Elkies28.K28Q035.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138932 : Fin 149155) 373393
    Elkies28.K28Q035.datum340.translatedRoot Elkies28.K28Q035.datum341.translatedRoot Elkies28.K28Q035.datum342.translatedRoot
    Elkies28.K28Q035.datum340.exponent Elkies28.K28Q035.datum341.exponent Elkies28.K28Q035.datum342.exponent
    Elkies28.K28Q035.datum340.root Elkies28.K28Q035.datum341.root Elkies28.K28Q035.datum342.root
    31757 31758 31759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum340 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum340 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum341 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum341 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum341 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum342 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum342 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138932) =
      [(31757, 2), (31758, 2), (31759, 2)])

/-- Fully split scalar CSR row 138933, above 373487. -/
theorem row_138933 : ordinaryPi (FullData.A.row (138933 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373487) := ⟨Elkies28.K28Q035.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138933 : Fin 149155) 373487
    Elkies28.K28Q035.datum347.translatedRoot Elkies28.K28Q035.datum348.translatedRoot Elkies28.K28Q035.datum349.translatedRoot
    Elkies28.K28Q035.datum347.exponent Elkies28.K28Q035.datum348.exponent Elkies28.K28Q035.datum349.exponent
    Elkies28.K28Q035.datum347.root Elkies28.K28Q035.datum348.root Elkies28.K28Q035.datum349.root
    31764 31765 31766
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum347 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum347 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31764, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum348 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum348 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum349 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum349 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31766, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138933) =
      [(31764, 2), (31765, 2), (31766, 2)])

/-- Fully split scalar CSR row 138934, above 373631. -/
theorem row_138934 : ordinaryPi (FullData.A.row (138934 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373631) := ⟨Elkies28.K28Q035.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138934 : Fin 149155) 373631
    Elkies28.K28Q035.datum358.translatedRoot Elkies28.K28Q035.datum359.translatedRoot Elkies28.K28Q035.datum360.translatedRoot
    Elkies28.K28Q035.datum358.exponent Elkies28.K28Q035.datum359.exponent Elkies28.K28Q035.datum360.exponent
    Elkies28.K28Q035.datum358.root Elkies28.K28Q035.datum359.root Elkies28.K28Q035.datum360.root
    31775 31776 31777
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum358 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum358 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31775, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum359 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum359 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31776, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum360 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum360 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31777, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138934) =
      [(31775, 2), (31776, 2), (31777, 2)])

/-- Fully split scalar CSR row 138935, above 373837. -/
theorem row_138935 : ordinaryPi (FullData.A.row (138935 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373837) := ⟨Elkies28.K28Q035.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138935 : Fin 149155) 373837
    Elkies28.K28Q035.datum369.translatedRoot Elkies28.K28Q035.datum370.translatedRoot Elkies28.K28Q035.datum371.translatedRoot
    Elkies28.K28Q035.datum369.exponent Elkies28.K28Q035.datum370.exponent Elkies28.K28Q035.datum371.exponent
    Elkies28.K28Q035.datum369.root Elkies28.K28Q035.datum370.root Elkies28.K28Q035.datum371.root
    31786 31787 31788
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum369 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum369 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum369 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum370 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum370 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31787, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum371 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum371 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31788, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138935) =
      [(31786, 2), (31787, 2), (31788, 2)])

/-- Fully split scalar CSR row 138936, above 373861. -/
theorem row_138936 : ordinaryPi (FullData.A.row (138936 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373861) := ⟨Elkies28.K28Q035.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138936 : Fin 149155) 373861
    Elkies28.K28Q035.datum373.translatedRoot Elkies28.K28Q035.datum374.translatedRoot Elkies28.K28Q035.datum375.translatedRoot
    Elkies28.K28Q035.datum373.exponent Elkies28.K28Q035.datum374.exponent Elkies28.K28Q035.datum375.exponent
    Elkies28.K28Q035.datum373.root Elkies28.K28Q035.datum374.root Elkies28.K28Q035.datum375.root
    31790 31791 31792
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum373 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum373 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum373 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum374 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum374 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum374 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum375 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum375 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum375 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31792, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138936) =
      [(31790, 2), (31791, 2), (31792, 2)])

/-- Fully split scalar CSR row 138937, above 373903. -/
theorem row_138937 : ordinaryPi (FullData.A.row (138937 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 373903) := ⟨Elkies28.K28Q035.datum376.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138937 : Fin 149155) 373903
    Elkies28.K28Q035.datum376.translatedRoot Elkies28.K28Q035.datum377.translatedRoot Elkies28.K28Q035.datum378.translatedRoot
    Elkies28.K28Q035.datum376.exponent Elkies28.K28Q035.datum377.exponent Elkies28.K28Q035.datum378.exponent
    Elkies28.K28Q035.datum376.root Elkies28.K28Q035.datum377.root Elkies28.K28Q035.datum378.root
    31793 31794 31795
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum376 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum376 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum376 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum377 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum377 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum377 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum377 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum377 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31794, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum378 ∈ Elkies28.K28C158.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum378 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum378 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum378 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum378 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31795, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138937) =
      [(31793, 2), (31794, 2), (31795, 2)])

/-- Fully split scalar CSR row 138938, above 374123. -/
theorem row_138938 : ordinaryPi (FullData.A.row (138938 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 374123) := ⟨Elkies28.K28Q035.datum391.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138938 : Fin 149155) 374123
    Elkies28.K28Q035.datum391.translatedRoot Elkies28.K28Q035.datum392.translatedRoot Elkies28.K28Q035.datum393.translatedRoot
    Elkies28.K28Q035.datum391.exponent Elkies28.K28Q035.datum392.exponent Elkies28.K28Q035.datum393.exponent
    Elkies28.K28Q035.datum391.root Elkies28.K28Q035.datum392.root Elkies28.K28Q035.datum393.root
    31808 31809 31810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum391 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum391 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum392 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum392 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum392 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum392 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum392 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum393 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum393 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum393 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138938) =
      [(31808, 2), (31809, 2), (31810, 2)])

/-- Fully split scalar CSR row 138939, above 374159. -/
theorem row_138939 : ordinaryPi (FullData.A.row (138939 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 374159) := ⟨Elkies28.K28Q035.datum395.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138939 : Fin 149155) 374159
    Elkies28.K28Q035.datum395.translatedRoot Elkies28.K28Q035.datum396.translatedRoot Elkies28.K28Q035.datum397.translatedRoot
    Elkies28.K28Q035.datum395.exponent Elkies28.K28Q035.datum396.exponent Elkies28.K28Q035.datum397.exponent
    Elkies28.K28Q035.datum395.root Elkies28.K28Q035.datum396.root Elkies28.K28Q035.datum397.root
    31812 31813 31814
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum395 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum395 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum395 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum396 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum396 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum397 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum397 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31814, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138939) =
      [(31812, 2), (31813, 2), (31814, 2)])

/-- Fully split scalar CSR row 138940, above 374177. -/
theorem row_138940 : ordinaryPi (FullData.A.row (138940 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 374177) := ⟨Elkies28.K28Q035.datum398.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138940 : Fin 149155) 374177
    Elkies28.K28Q035.datum398.translatedRoot Elkies28.K28Q035.datum399.translatedRoot Elkies28.K28Q036.datum000.translatedRoot
    Elkies28.K28Q035.datum398.exponent Elkies28.K28Q035.datum399.exponent Elkies28.K28Q036.datum000.exponent
    Elkies28.K28Q035.datum398.root Elkies28.K28Q035.datum399.root Elkies28.K28Q036.datum000.root
    31815 31816 31817
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum398 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum398 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum399 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum399 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum399 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum399 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum399 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31816, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum000 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum000 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum000 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31817, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138940) =
      [(31815, 2), (31816, 2), (31817, 2)])

/-- Fully split scalar CSR row 138941, above 374389. -/
theorem row_138941 : ordinaryPi (FullData.A.row (138941 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 374389) := ⟨Elkies28.K28Q036.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138941 : Fin 149155) 374389
    Elkies28.K28Q036.datum007.translatedRoot Elkies28.K28Q036.datum008.translatedRoot Elkies28.K28Q036.datum009.translatedRoot
    Elkies28.K28Q036.datum007.exponent Elkies28.K28Q036.datum008.exponent Elkies28.K28Q036.datum009.exponent
    Elkies28.K28Q036.datum007.root Elkies28.K28Q036.datum008.root Elkies28.K28Q036.datum009.root
    31824 31825 31826
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum007 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum007 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum008 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum008 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31825, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum009 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum009 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31826, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138941) =
      [(31824, 2), (31825, 2), (31826, 2)])

/-- Fully split scalar CSR row 138942, above 374447. -/
theorem row_138942 : ordinaryPi (FullData.A.row (138942 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 374447) := ⟨Elkies28.K28Q036.datum011.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138942 : Fin 149155) 374447
    Elkies28.K28Q036.datum011.translatedRoot Elkies28.K28Q036.datum012.translatedRoot Elkies28.K28Q036.datum013.translatedRoot
    Elkies28.K28Q036.datum011.exponent Elkies28.K28Q036.datum012.exponent Elkies28.K28Q036.datum013.exponent
    Elkies28.K28Q036.datum011.root Elkies28.K28Q036.datum012.root Elkies28.K28Q036.datum013.root
    31828 31829 31830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum011 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum011 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum012 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum012 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum013 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum013 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum013 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138942) =
      [(31828, 2), (31829, 2), (31830, 2)])

/-- Fully split scalar CSR row 138943, above 374639. -/
theorem row_138943 : ordinaryPi (FullData.A.row (138943 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 374639) := ⟨Elkies28.K28Q036.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138943 : Fin 149155) 374639
    Elkies28.K28Q036.datum021.translatedRoot Elkies28.K28Q036.datum022.translatedRoot Elkies28.K28Q036.datum023.translatedRoot
    Elkies28.K28Q036.datum021.exponent Elkies28.K28Q036.datum022.exponent Elkies28.K28Q036.datum023.exponent
    Elkies28.K28Q036.datum021.root Elkies28.K28Q036.datum022.root Elkies28.K28Q036.datum023.root
    31838 31839 31840
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum021 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum021 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31838, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum022 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum022 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum023 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum023 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31840, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138943) =
      [(31838, 2), (31839, 2), (31840, 2)])

/-- Fully split scalar CSR row 138944, above 374771. -/
theorem row_138944 : ordinaryPi (FullData.A.row (138944 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 374771) := ⟨Elkies28.K28Q036.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138944 : Fin 149155) 374771
    Elkies28.K28Q036.datum032.translatedRoot Elkies28.K28Q036.datum033.translatedRoot Elkies28.K28Q036.datum034.translatedRoot
    Elkies28.K28Q036.datum032.exponent Elkies28.K28Q036.datum033.exponent Elkies28.K28Q036.datum034.exponent
    Elkies28.K28Q036.datum032.root Elkies28.K28Q036.datum033.root Elkies28.K28Q036.datum034.root
    31849 31850 31851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum032 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum032 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum032 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum033 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum033 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum033 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum034 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum034 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum034 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138944) =
      [(31849, 2), (31850, 2), (31851, 2)])

/-- Fully split scalar CSR row 138945, above 374819. -/
theorem row_138945 : ordinaryPi (FullData.A.row (138945 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 374819) := ⟨Elkies28.K28Q036.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (138945 : Fin 149155) 374819
    Elkies28.K28Q036.datum039.translatedRoot Elkies28.K28Q036.datum040.translatedRoot Elkies28.K28Q036.datum041.translatedRoot
    Elkies28.K28Q036.datum039.exponent Elkies28.K28Q036.datum040.exponent Elkies28.K28Q036.datum041.exponent
    Elkies28.K28Q036.datum039.root Elkies28.K28Q036.datum040.root Elkies28.K28Q036.datum041.root
    31856 31857 31858
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum039 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum039 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31856, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum040 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum040 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31857, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum041 ∈ Elkies28.K28C159.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum041 ∈ Elkies28.K28T00N019.rawData := by
        rw [Elkies28.K28T00N019.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum041 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨31858, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 138945) =
      [(31856, 2), (31857, 2), (31858, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
