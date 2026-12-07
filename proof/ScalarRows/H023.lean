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
/-- Fully split scalar CSR row 135946, above 149627. -/
theorem row_135946 : ordinaryPi (FullData.A.row (135946 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 149627) := ⟨Elkies28.K28R069.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135946 : Fin 149155) 149627
    Elkies28.K28R069.datum054.translatedRoot Elkies28.K28R069.datum055.translatedRoot Elkies28.K28R069.datum056.translatedRoot
    Elkies28.K28R069.datum054.exponent Elkies28.K28R069.datum055.exponent Elkies28.K28R069.datum056.exponent
    Elkies28.K28R069.datum054.root Elkies28.K28R069.datum055.root Elkies28.K28R069.datum056.root
    13871 13872 13873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum054 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum054 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum055 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum055 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum056 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum056 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135946) =
      [(13871, 2), (13872, 2), (13873, 2)])

/-- Fully split scalar CSR row 135947, above 149731. -/
theorem row_135947 : ordinaryPi (FullData.A.row (135947 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 149731) := ⟨Elkies28.K28R069.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135947 : Fin 149155) 149731
    Elkies28.K28R069.datum061.translatedRoot Elkies28.K28R069.datum062.translatedRoot Elkies28.K28R069.datum063.translatedRoot
    Elkies28.K28R069.datum061.exponent Elkies28.K28R069.datum062.exponent Elkies28.K28R069.datum063.exponent
    Elkies28.K28R069.datum061.root Elkies28.K28R069.datum062.root Elkies28.K28R069.datum063.root
    13878 13879 13880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum061 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum061 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum062 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum062 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum063 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum063 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135947) =
      [(13878, 2), (13879, 2), (13880, 2)])

/-- Fully split scalar CSR row 135948, above 149767. -/
theorem row_135948 : ordinaryPi (FullData.A.row (135948 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 149767) := ⟨Elkies28.K28R069.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135948 : Fin 149155) 149767
    Elkies28.K28R069.datum065.translatedRoot Elkies28.K28R069.datum066.translatedRoot Elkies28.K28R069.datum067.translatedRoot
    Elkies28.K28R069.datum065.exponent Elkies28.K28R069.datum066.exponent Elkies28.K28R069.datum067.exponent
    Elkies28.K28R069.datum065.root Elkies28.K28R069.datum066.root Elkies28.K28R069.datum067.root
    13882 13883 13884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum065 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum065 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum066 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum066 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum067 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum067 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135948) =
      [(13882, 2), (13883, 2), (13884, 2)])

/-- Fully split scalar CSR row 135949, above 149771. -/
theorem row_135949 : ordinaryPi (FullData.A.row (135949 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 149771) := ⟨Elkies28.K28R069.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135949 : Fin 149155) 149771
    Elkies28.K28R069.datum068.translatedRoot Elkies28.K28R069.datum069.translatedRoot Elkies28.K28R069.datum070.translatedRoot
    Elkies28.K28R069.datum068.exponent Elkies28.K28R069.datum069.exponent Elkies28.K28R069.datum070.exponent
    Elkies28.K28R069.datum068.root Elkies28.K28R069.datum069.root Elkies28.K28R069.datum070.root
    13885 13886 13887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum068 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum068 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum069 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum069 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum070 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum070 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135949) =
      [(13885, 2), (13886, 2), (13887, 2)])

/-- Fully split scalar CSR row 135950, above 149861. -/
theorem row_135950 : ordinaryPi (FullData.A.row (135950 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 149861) := ⟨Elkies28.K28R069.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135950 : Fin 149155) 149861
    Elkies28.K28R069.datum076.translatedRoot Elkies28.K28R069.datum077.translatedRoot Elkies28.K28R069.datum078.translatedRoot
    Elkies28.K28R069.datum076.exponent Elkies28.K28R069.datum077.exponent Elkies28.K28R069.datum078.exponent
    Elkies28.K28R069.datum076.root Elkies28.K28R069.datum077.root Elkies28.K28R069.datum078.root
    13893 13894 13895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum076 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum076 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum076 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum077 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum077 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum077 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum078 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum078 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum078 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135950) =
      [(13893, 2), (13894, 2), (13895, 2)])

/-- Fully split scalar CSR row 135951, above 149899. -/
theorem row_135951 : ordinaryPi (FullData.A.row (135951 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 149899) := ⟨Elkies28.K28R069.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135951 : Fin 149155) 149899
    Elkies28.K28R069.datum082.translatedRoot Elkies28.K28R069.datum083.translatedRoot Elkies28.K28R069.datum084.translatedRoot
    Elkies28.K28R069.datum082.exponent Elkies28.K28R069.datum083.exponent Elkies28.K28R069.datum084.exponent
    Elkies28.K28R069.datum082.root Elkies28.K28R069.datum083.root Elkies28.K28R069.datum084.root
    13899 13900 13901
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum082 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum082 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13899, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum083 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum083 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13900, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum084 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum084 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13901, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135951) =
      [(13899, 2), (13900, 2), (13901, 2)])

/-- Fully split scalar CSR row 135952, above 149939. -/
theorem row_135952 : ordinaryPi (FullData.A.row (135952 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 149939) := ⟨Elkies28.K28R069.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135952 : Fin 149155) 149939
    Elkies28.K28R069.datum088.translatedRoot Elkies28.K28R069.datum089.translatedRoot Elkies28.K28R069.datum090.translatedRoot
    Elkies28.K28R069.datum088.exponent Elkies28.K28R069.datum089.exponent Elkies28.K28R069.datum090.exponent
    Elkies28.K28R069.datum088.root Elkies28.K28R069.datum089.root Elkies28.K28R069.datum090.root
    13905 13906 13907
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum088 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum088 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13905, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum089 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum089 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13906, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum090 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum090 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13907, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135952) =
      [(13905, 2), (13906, 2), (13907, 2)])

/-- Fully split scalar CSR row 135953, above 150151. -/
theorem row_135953 : ordinaryPi (FullData.A.row (135953 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150151) := ⟨Elkies28.K28R069.datum100.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135953 : Fin 149155) 150151
    Elkies28.K28R069.datum100.translatedRoot Elkies28.K28R069.datum101.translatedRoot Elkies28.K28R069.datum102.translatedRoot
    Elkies28.K28R069.datum100.exponent Elkies28.K28R069.datum101.exponent Elkies28.K28R069.datum102.exponent
    Elkies28.K28R069.datum100.root Elkies28.K28R069.datum101.root Elkies28.K28R069.datum102.root
    13917 13918 13919
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum100 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum100 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13917, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum101 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum101 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum102 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum102 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum102 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13919, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135953) =
      [(13917, 2), (13918, 2), (13919, 2)])

/-- Fully split scalar CSR row 135954, above 150169. -/
theorem row_135954 : ordinaryPi (FullData.A.row (135954 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150169) := ⟨Elkies28.K28R069.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135954 : Fin 149155) 150169
    Elkies28.K28R069.datum103.translatedRoot Elkies28.K28R069.datum104.translatedRoot Elkies28.K28R069.datum105.translatedRoot
    Elkies28.K28R069.datum103.exponent Elkies28.K28R069.datum104.exponent Elkies28.K28R069.datum105.exponent
    Elkies28.K28R069.datum103.root Elkies28.K28R069.datum104.root Elkies28.K28R069.datum105.root
    13920 13921 13922
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum103 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum103 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13920, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum104 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum104 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum105 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum105 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13922, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135954) =
      [(13920, 2), (13921, 2), (13922, 2)])

/-- Fully split scalar CSR row 135955, above 150197. -/
theorem row_135955 : ordinaryPi (FullData.A.row (135955 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150197) := ⟨Elkies28.K28R069.datum107.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135955 : Fin 149155) 150197
    Elkies28.K28R069.datum107.translatedRoot Elkies28.K28R069.datum108.translatedRoot Elkies28.K28R069.datum109.translatedRoot
    Elkies28.K28R069.datum107.exponent Elkies28.K28R069.datum108.exponent Elkies28.K28R069.datum109.exponent
    Elkies28.K28R069.datum107.root Elkies28.K28R069.datum108.root Elkies28.K28R069.datum109.root
    13924 13925 13926
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum107 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum107 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13924, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum108 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum108 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13925, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum109 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum109 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13926, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135955) =
      [(13924, 2), (13925, 2), (13926, 2)])

/-- Fully split scalar CSR row 135956, above 150223. -/
theorem row_135956 : ordinaryPi (FullData.A.row (135956 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150223) := ⟨Elkies28.K28R069.datum115.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135956 : Fin 149155) 150223
    Elkies28.K28R069.datum115.translatedRoot Elkies28.K28R069.datum116.translatedRoot Elkies28.K28R069.datum117.translatedRoot
    Elkies28.K28R069.datum115.exponent Elkies28.K28R069.datum116.exponent Elkies28.K28R069.datum117.exponent
    Elkies28.K28R069.datum115.root Elkies28.K28R069.datum116.root Elkies28.K28R069.datum117.root
    13932 13933 13934
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum115 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum115 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum116 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum116 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13933, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum117 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum117 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13934, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135956) =
      [(13932, 2), (13933, 2), (13934, 2)])

/-- Fully split scalar CSR row 135957, above 150377. -/
theorem row_135957 : ordinaryPi (FullData.A.row (135957 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150377) := ⟨Elkies28.K28R069.datum122.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135957 : Fin 149155) 150377
    Elkies28.K28R069.datum122.translatedRoot Elkies28.K28R069.datum123.translatedRoot Elkies28.K28R069.datum124.translatedRoot
    Elkies28.K28R069.datum122.exponent Elkies28.K28R069.datum123.exponent Elkies28.K28R069.datum124.exponent
    Elkies28.K28R069.datum122.root Elkies28.K28R069.datum123.root Elkies28.K28R069.datum124.root
    13939 13940 13941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum122 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum122 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum122 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum122 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum122 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum123 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum123 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum123 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum124 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum124 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135957) =
      [(13939, 2), (13940, 2), (13941, 2)])

/-- Fully split scalar CSR row 135958, above 150583. -/
theorem row_135958 : ordinaryPi (FullData.A.row (135958 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150583) := ⟨Elkies28.K28R069.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135958 : Fin 149155) 150583
    Elkies28.K28R069.datum134.translatedRoot Elkies28.K28R069.datum135.translatedRoot Elkies28.K28R069.datum136.translatedRoot
    Elkies28.K28R069.datum134.exponent Elkies28.K28R069.datum135.exponent Elkies28.K28R069.datum136.exponent
    Elkies28.K28R069.datum134.root Elkies28.K28R069.datum135.root Elkies28.K28R069.datum136.root
    13951 13952 13953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum134 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum134 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum135 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum135 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum135 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum136 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum136 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135958) =
      [(13951, 2), (13952, 2), (13953, 2)])

/-- Fully split scalar CSR row 135959, above 150587. -/
theorem row_135959 : ordinaryPi (FullData.A.row (135959 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150587) := ⟨Elkies28.K28R069.datum137.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135959 : Fin 149155) 150587
    Elkies28.K28R069.datum137.translatedRoot Elkies28.K28R069.datum138.translatedRoot Elkies28.K28R069.datum139.translatedRoot
    Elkies28.K28R069.datum137.exponent Elkies28.K28R069.datum138.exponent Elkies28.K28R069.datum139.exponent
    Elkies28.K28R069.datum137.root Elkies28.K28R069.datum138.root Elkies28.K28R069.datum139.root
    13954 13955 13956
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum137 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum137 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13954, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum138 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum138 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum139 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum139 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13956, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135959) =
      [(13954, 2), (13955, 2), (13956, 2)])

/-- Fully split scalar CSR row 135960, above 150617. -/
theorem row_135960 : ordinaryPi (FullData.A.row (135960 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150617) := ⟨Elkies28.K28R069.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135960 : Fin 149155) 150617
    Elkies28.K28R069.datum141.translatedRoot Elkies28.K28R069.datum142.translatedRoot Elkies28.K28R069.datum143.translatedRoot
    Elkies28.K28R069.datum141.exponent Elkies28.K28R069.datum142.exponent Elkies28.K28R069.datum143.exponent
    Elkies28.K28R069.datum141.root Elkies28.K28R069.datum142.root Elkies28.K28R069.datum143.root
    13958 13959 13960
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum141 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum141 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum142 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum142 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum142 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum143 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum143 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum143 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13960, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135960) =
      [(13958, 2), (13959, 2), (13960, 2)])

/-- Fully split scalar CSR row 135961, above 150869. -/
theorem row_135961 : ordinaryPi (FullData.A.row (135961 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150869) := ⟨Elkies28.K28R069.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135961 : Fin 149155) 150869
    Elkies28.K28R069.datum148.translatedRoot Elkies28.K28R069.datum149.translatedRoot Elkies28.K28R069.datum150.translatedRoot
    Elkies28.K28R069.datum148.exponent Elkies28.K28R069.datum149.exponent Elkies28.K28R069.datum150.exponent
    Elkies28.K28R069.datum148.root Elkies28.K28R069.datum149.root Elkies28.K28R069.datum150.root
    13965 13966 13967
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum148 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum148 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13965, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum149 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum149 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13966, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum150 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum150 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13967, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135961) =
      [(13965, 2), (13966, 2), (13967, 2)])

/-- Fully split scalar CSR row 135962, above 150901. -/
theorem row_135962 : ordinaryPi (FullData.A.row (135962 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150901) := ⟨Elkies28.K28R069.datum153.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135962 : Fin 149155) 150901
    Elkies28.K28R069.datum153.translatedRoot Elkies28.K28R069.datum154.translatedRoot Elkies28.K28R069.datum155.translatedRoot
    Elkies28.K28R069.datum153.exponent Elkies28.K28R069.datum154.exponent Elkies28.K28R069.datum155.exponent
    Elkies28.K28R069.datum153.root Elkies28.K28R069.datum154.root Elkies28.K28R069.datum155.root
    13970 13971 13972
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum153 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum153 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum154 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum154 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13971, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum155 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum155 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum155 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13972, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135962) =
      [(13970, 2), (13971, 2), (13972, 2)])

/-- Fully split scalar CSR row 135963, above 150907. -/
theorem row_135963 : ordinaryPi (FullData.A.row (135963 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150907) := ⟨Elkies28.K28R069.datum156.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135963 : Fin 149155) 150907
    Elkies28.K28R069.datum156.translatedRoot Elkies28.K28R069.datum157.translatedRoot Elkies28.K28R069.datum158.translatedRoot
    Elkies28.K28R069.datum156.exponent Elkies28.K28R069.datum157.exponent Elkies28.K28R069.datum158.exponent
    Elkies28.K28R069.datum156.root Elkies28.K28R069.datum157.root Elkies28.K28R069.datum158.root
    13973 13974 13975
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum156 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum156 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum156 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum157 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum157 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13974, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum158 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum158 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13975, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135963) =
      [(13973, 2), (13974, 2), (13975, 2)])

/-- Fully split scalar CSR row 135964, above 150959. -/
theorem row_135964 : ordinaryPi (FullData.A.row (135964 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150959) := ⟨Elkies28.K28R069.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135964 : Fin 149155) 150959
    Elkies28.K28R069.datum160.translatedRoot Elkies28.K28R069.datum161.translatedRoot Elkies28.K28R069.datum162.translatedRoot
    Elkies28.K28R069.datum160.exponent Elkies28.K28R069.datum161.exponent Elkies28.K28R069.datum162.exponent
    Elkies28.K28R069.datum160.root Elkies28.K28R069.datum161.root Elkies28.K28R069.datum162.root
    13977 13978 13979
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum160 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum160 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum160 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13977, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum161 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum161 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum162 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum162 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13979, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135964) =
      [(13977, 2), (13978, 2), (13979, 2)])

/-- Fully split scalar CSR row 135965, above 150961. -/
theorem row_135965 : ordinaryPi (FullData.A.row (135965 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 150961) := ⟨Elkies28.K28R069.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135965 : Fin 149155) 150961
    Elkies28.K28R069.datum163.translatedRoot Elkies28.K28R069.datum164.translatedRoot Elkies28.K28R069.datum165.translatedRoot
    Elkies28.K28R069.datum163.exponent Elkies28.K28R069.datum164.exponent Elkies28.K28R069.datum165.exponent
    Elkies28.K28R069.datum163.root Elkies28.K28R069.datum164.root Elkies28.K28R069.datum165.root
    13980 13981 13982
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum163 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum163 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13980, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum164 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum164 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum164 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13981, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum165 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum165 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum165 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13982, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135965) =
      [(13980, 2), (13981, 2), (13982, 2)])

/-- Fully split scalar CSR row 135966, above 151009. -/
theorem row_135966 : ordinaryPi (FullData.A.row (135966 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151009) := ⟨Elkies28.K28R069.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135966 : Fin 149155) 151009
    Elkies28.K28R069.datum168.translatedRoot Elkies28.K28R069.datum169.translatedRoot Elkies28.K28R069.datum170.translatedRoot
    Elkies28.K28R069.datum168.exponent Elkies28.K28R069.datum169.exponent Elkies28.K28R069.datum170.exponent
    Elkies28.K28R069.datum168.root Elkies28.K28R069.datum169.root Elkies28.K28R069.datum170.root
    13985 13986 13987
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum168 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum168 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13985, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum169 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum169 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum170 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum170 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13987, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135966) =
      [(13985, 2), (13986, 2), (13987, 2)])

/-- Fully split scalar CSR row 135967, above 151121. -/
theorem row_135967 : ordinaryPi (FullData.A.row (135967 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151121) := ⟨Elkies28.K28R069.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135967 : Fin 149155) 151121
    Elkies28.K28R069.datum175.translatedRoot Elkies28.K28R069.datum176.translatedRoot Elkies28.K28R069.datum177.translatedRoot
    Elkies28.K28R069.datum175.exponent Elkies28.K28R069.datum176.exponent Elkies28.K28R069.datum177.exponent
    Elkies28.K28R069.datum175.root Elkies28.K28R069.datum176.root Elkies28.K28R069.datum177.root
    13992 13993 13994
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum175 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum175 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13992, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum176 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum176 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum176 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13993, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum177 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum177 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum177 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13994, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135967) =
      [(13992, 2), (13993, 2), (13994, 2)])

/-- Fully split scalar CSR row 135968, above 151189. -/
theorem row_135968 : ordinaryPi (FullData.A.row (135968 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151189) := ⟨Elkies28.K28R069.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135968 : Fin 149155) 151189
    Elkies28.K28R069.datum181.translatedRoot Elkies28.K28R069.datum182.translatedRoot Elkies28.K28R069.datum183.translatedRoot
    Elkies28.K28R069.datum181.exponent Elkies28.K28R069.datum182.exponent Elkies28.K28R069.datum183.exponent
    Elkies28.K28R069.datum181.root Elkies28.K28R069.datum182.root Elkies28.K28R069.datum183.root
    13998 13999 14000
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum181 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum181 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13998, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum182 ∈ Elkies28.K28C069.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum182 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum182 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨13999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum183 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum183 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum183 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14000, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135968) =
      [(13998, 2), (13999, 2), (14000, 2)])

/-- Fully split scalar CSR row 135969, above 151237. -/
theorem row_135969 : ordinaryPi (FullData.A.row (135969 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151237) := ⟨Elkies28.K28R069.datum186.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135969 : Fin 149155) 151237
    Elkies28.K28R069.datum186.translatedRoot Elkies28.K28R069.datum187.translatedRoot Elkies28.K28R069.datum188.translatedRoot
    Elkies28.K28R069.datum186.exponent Elkies28.K28R069.datum187.exponent Elkies28.K28R069.datum188.exponent
    Elkies28.K28R069.datum186.root Elkies28.K28R069.datum187.root Elkies28.K28R069.datum188.root
    14003 14004 14005
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum186 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum186 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum187 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum187 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum187 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14004, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum188 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum188 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum188 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14005, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135969) =
      [(14003, 2), (14004, 2), (14005, 2)])

/-- Fully split scalar CSR row 135970, above 151337. -/
theorem row_135970 : ordinaryPi (FullData.A.row (135970 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151337) := ⟨Elkies28.K28R069.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135970 : Fin 149155) 151337
    Elkies28.K28R069.datum196.translatedRoot Elkies28.K28R069.datum197.translatedRoot Elkies28.K28R069.datum198.translatedRoot
    Elkies28.K28R069.datum196.exponent Elkies28.K28R069.datum197.exponent Elkies28.K28R069.datum198.exponent
    Elkies28.K28R069.datum196.root Elkies28.K28R069.datum197.root Elkies28.K28R069.datum198.root
    14013 14014 14015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum196 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum196 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum197 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum197 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum198 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum198 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135970) =
      [(14013, 2), (14014, 2), (14015, 2)])

/-- Fully split scalar CSR row 135971, above 151357. -/
theorem row_135971 : ordinaryPi (FullData.A.row (135971 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151357) := ⟨Elkies28.K28R070.datum000.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135971 : Fin 149155) 151357
    Elkies28.K28R070.datum000.translatedRoot Elkies28.K28R070.datum001.translatedRoot Elkies28.K28R070.datum002.translatedRoot
    Elkies28.K28R070.datum000.exponent Elkies28.K28R070.datum001.exponent Elkies28.K28R070.datum002.exponent
    Elkies28.K28R070.datum000.root Elkies28.K28R070.datum001.root Elkies28.K28R070.datum002.root
    14017 14018 14019
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum000 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum000 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14017, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum001 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum001 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum002 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum002 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14019, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135971) =
      [(14017, 2), (14018, 2), (14019, 2)])

/-- Fully split scalar CSR row 135972, above 151381. -/
theorem row_135972 : ordinaryPi (FullData.A.row (135972 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151381) := ⟨Elkies28.K28R070.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135972 : Fin 149155) 151381
    Elkies28.K28R070.datum004.translatedRoot Elkies28.K28R070.datum005.translatedRoot Elkies28.K28R070.datum006.translatedRoot
    Elkies28.K28R070.datum004.exponent Elkies28.K28R070.datum005.exponent Elkies28.K28R070.datum006.exponent
    Elkies28.K28R070.datum004.root Elkies28.K28R070.datum005.root Elkies28.K28R070.datum006.root
    14021 14022 14023
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum004 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum004 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum005 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum005 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum006 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum006 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14023, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135972) =
      [(14021, 2), (14022, 2), (14023, 2)])

/-- Fully split scalar CSR row 135973, above 151391. -/
theorem row_135973 : ordinaryPi (FullData.A.row (135973 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151391) := ⟨Elkies28.K28R070.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135973 : Fin 149155) 151391
    Elkies28.K28R070.datum007.translatedRoot Elkies28.K28R070.datum008.translatedRoot Elkies28.K28R070.datum009.translatedRoot
    Elkies28.K28R070.datum007.exponent Elkies28.K28R070.datum008.exponent Elkies28.K28R070.datum009.exponent
    Elkies28.K28R070.datum007.root Elkies28.K28R070.datum008.root Elkies28.K28R070.datum009.root
    14024 14025 14026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum007 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum007 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum008 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum008 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum009 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum009 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135973) =
      [(14024, 2), (14025, 2), (14026, 2)])

/-- Fully split scalar CSR row 135974, above 151523. -/
theorem row_135974 : ordinaryPi (FullData.A.row (135974 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151523) := ⟨Elkies28.K28R070.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135974 : Fin 149155) 151523
    Elkies28.K28R070.datum016.translatedRoot Elkies28.K28R070.datum017.translatedRoot Elkies28.K28R070.datum018.translatedRoot
    Elkies28.K28R070.datum016.exponent Elkies28.K28R070.datum017.exponent Elkies28.K28R070.datum018.exponent
    Elkies28.K28R070.datum016.root Elkies28.K28R070.datum017.root Elkies28.K28R070.datum018.root
    14033 14034 14035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum016 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum016 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum016 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum017 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum017 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum018 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum018 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135974) =
      [(14033, 2), (14034, 2), (14035, 2)])

/-- Fully split scalar CSR row 135975, above 151531. -/
theorem row_135975 : ordinaryPi (FullData.A.row (135975 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151531) := ⟨Elkies28.K28R070.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135975 : Fin 149155) 151531
    Elkies28.K28R070.datum019.translatedRoot Elkies28.K28R070.datum020.translatedRoot Elkies28.K28R070.datum021.translatedRoot
    Elkies28.K28R070.datum019.exponent Elkies28.K28R070.datum020.exponent Elkies28.K28R070.datum021.exponent
    Elkies28.K28R070.datum019.root Elkies28.K28R070.datum020.root Elkies28.K28R070.datum021.root
    14036 14037 14038
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum019 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum019 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14036, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum020 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum020 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14037, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum021 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum021 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14038, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135975) =
      [(14036, 2), (14037, 2), (14038, 2)])

/-- Fully split scalar CSR row 135976, above 151561. -/
theorem row_135976 : ordinaryPi (FullData.A.row (135976 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151561) := ⟨Elkies28.K28R070.datum024.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135976 : Fin 149155) 151561
    Elkies28.K28R070.datum024.translatedRoot Elkies28.K28R070.datum025.translatedRoot Elkies28.K28R070.datum026.translatedRoot
    Elkies28.K28R070.datum024.exponent Elkies28.K28R070.datum025.exponent Elkies28.K28R070.datum026.exponent
    Elkies28.K28R070.datum024.root Elkies28.K28R070.datum025.root Elkies28.K28R070.datum026.root
    14041 14042 14043
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum024 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum024 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum024 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum024 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum024 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14041, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum025 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum025 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14042, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum026 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum026 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14043, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135976) =
      [(14041, 2), (14042, 2), (14043, 2)])

/-- Fully split scalar CSR row 135977, above 151573. -/
theorem row_135977 : ordinaryPi (FullData.A.row (135977 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151573) := ⟨Elkies28.K28R070.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135977 : Fin 149155) 151573
    Elkies28.K28R070.datum027.translatedRoot Elkies28.K28R070.datum028.translatedRoot Elkies28.K28R070.datum029.translatedRoot
    Elkies28.K28R070.datum027.exponent Elkies28.K28R070.datum028.exponent Elkies28.K28R070.datum029.exponent
    Elkies28.K28R070.datum027.root Elkies28.K28R070.datum028.root Elkies28.K28R070.datum029.root
    14044 14045 14046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum027 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum027 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum028 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum028 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum028 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum029 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum029 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum029 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135977) =
      [(14044, 2), (14045, 2), (14046, 2)])

/-- Fully split scalar CSR row 135978, above 151643. -/
theorem row_135978 : ordinaryPi (FullData.A.row (135978 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151643) := ⟨Elkies28.K28R070.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135978 : Fin 149155) 151643
    Elkies28.K28R070.datum033.translatedRoot Elkies28.K28R070.datum034.translatedRoot Elkies28.K28R070.datum035.translatedRoot
    Elkies28.K28R070.datum033.exponent Elkies28.K28R070.datum034.exponent Elkies28.K28R070.datum035.exponent
    Elkies28.K28R070.datum033.root Elkies28.K28R070.datum034.root Elkies28.K28R070.datum035.root
    14050 14051 14052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum033 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum033 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum034 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum034 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum035 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum035 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum035 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135978) =
      [(14050, 2), (14051, 2), (14052, 2)])

/-- Fully split scalar CSR row 135979, above 151693. -/
theorem row_135979 : ordinaryPi (FullData.A.row (135979 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151693) := ⟨Elkies28.K28R070.datum040.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135979 : Fin 149155) 151693
    Elkies28.K28R070.datum040.translatedRoot Elkies28.K28R070.datum041.translatedRoot Elkies28.K28R070.datum042.translatedRoot
    Elkies28.K28R070.datum040.exponent Elkies28.K28R070.datum041.exponent Elkies28.K28R070.datum042.exponent
    Elkies28.K28R070.datum040.root Elkies28.K28R070.datum041.root Elkies28.K28R070.datum042.root
    14057 14058 14059
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum040 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum040 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum041 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum041 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum042 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum042 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum042 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14059, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135979) =
      [(14057, 2), (14058, 2), (14059, 2)])

/-- Fully split scalar CSR row 135980, above 151717. -/
theorem row_135980 : ordinaryPi (FullData.A.row (135980 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151717) := ⟨Elkies28.K28R070.datum044.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135980 : Fin 149155) 151717
    Elkies28.K28R070.datum044.translatedRoot Elkies28.K28R070.datum045.translatedRoot Elkies28.K28R070.datum046.translatedRoot
    Elkies28.K28R070.datum044.exponent Elkies28.K28R070.datum045.exponent Elkies28.K28R070.datum046.exponent
    Elkies28.K28R070.datum044.root Elkies28.K28R070.datum045.root Elkies28.K28R070.datum046.root
    14061 14062 14063
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum044 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum044 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum044 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14061, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum045 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum045 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14062, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum046 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum046 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14063, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135980) =
      [(14061, 2), (14062, 2), (14063, 2)])

/-- Fully split scalar CSR row 135981, above 151733. -/
theorem row_135981 : ordinaryPi (FullData.A.row (135981 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151733) := ⟨Elkies28.K28R070.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135981 : Fin 149155) 151733
    Elkies28.K28R070.datum048.translatedRoot Elkies28.K28R070.datum049.translatedRoot Elkies28.K28R070.datum050.translatedRoot
    Elkies28.K28R070.datum048.exponent Elkies28.K28R070.datum049.exponent Elkies28.K28R070.datum050.exponent
    Elkies28.K28R070.datum048.root Elkies28.K28R070.datum049.root Elkies28.K28R070.datum050.root
    14065 14066 14067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum048 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum048 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum048 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum049 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum049 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum049 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum050 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum050 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum050 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135981) =
      [(14065, 2), (14066, 2), (14067, 2)])

/-- Fully split scalar CSR row 135982, above 151813. -/
theorem row_135982 : ordinaryPi (FullData.A.row (135982 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 151813) := ⟨Elkies28.K28R070.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135982 : Fin 149155) 151813
    Elkies28.K28R070.datum053.translatedRoot Elkies28.K28R070.datum054.translatedRoot Elkies28.K28R070.datum055.translatedRoot
    Elkies28.K28R070.datum053.exponent Elkies28.K28R070.datum054.exponent Elkies28.K28R070.datum055.exponent
    Elkies28.K28R070.datum053.root Elkies28.K28R070.datum054.root Elkies28.K28R070.datum055.root
    14070 14071 14072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum053 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum053 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum054 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum054 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum055 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum055 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135982) =
      [(14070, 2), (14071, 2), (14072, 2)])

/-- Fully split scalar CSR row 135983, above 152027. -/
theorem row_135983 : ordinaryPi (FullData.A.row (135983 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152027) := ⟨Elkies28.K28R070.datum065.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135983 : Fin 149155) 152027
    Elkies28.K28R070.datum065.translatedRoot Elkies28.K28R070.datum066.translatedRoot Elkies28.K28R070.datum067.translatedRoot
    Elkies28.K28R070.datum065.exponent Elkies28.K28R070.datum066.exponent Elkies28.K28R070.datum067.exponent
    Elkies28.K28R070.datum065.root Elkies28.K28R070.datum066.root Elkies28.K28R070.datum067.root
    14082 14083 14084
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum065 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum065 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum065 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum065 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum065 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14082, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum066 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum066 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum066 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14083, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum067 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum067 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum067 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14084, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135983) =
      [(14082, 2), (14083, 2), (14084, 2)])

/-- Fully split scalar CSR row 135984, above 152039. -/
theorem row_135984 : ordinaryPi (FullData.A.row (135984 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152039) := ⟨Elkies28.K28R070.datum068.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135984 : Fin 149155) 152039
    Elkies28.K28R070.datum068.translatedRoot Elkies28.K28R070.datum069.translatedRoot Elkies28.K28R070.datum070.translatedRoot
    Elkies28.K28R070.datum068.exponent Elkies28.K28R070.datum069.exponent Elkies28.K28R070.datum070.exponent
    Elkies28.K28R070.datum068.root Elkies28.K28R070.datum069.root Elkies28.K28R070.datum070.root
    14085 14086 14087
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum068 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum068 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum068 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum069 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum069 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum069 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14086, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum070 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum070 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum070 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14087, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135984) =
      [(14085, 2), (14086, 2), (14087, 2)])

/-- Fully split scalar CSR row 135985, above 152077. -/
theorem row_135985 : ordinaryPi (FullData.A.row (135985 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152077) := ⟨Elkies28.K28R070.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135985 : Fin 149155) 152077
    Elkies28.K28R070.datum072.translatedRoot Elkies28.K28R070.datum073.translatedRoot Elkies28.K28R070.datum074.translatedRoot
    Elkies28.K28R070.datum072.exponent Elkies28.K28R070.datum073.exponent Elkies28.K28R070.datum074.exponent
    Elkies28.K28R070.datum072.root Elkies28.K28R070.datum073.root Elkies28.K28R070.datum074.root
    14089 14090 14091
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum072 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum072 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum072 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14089, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum073 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum073 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum073 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14090, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum074 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum074 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum074 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14091, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135985) =
      [(14089, 2), (14090, 2), (14091, 2)])

/-- Fully split scalar CSR row 135986, above 152219. -/
theorem row_135986 : ordinaryPi (FullData.A.row (135986 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152219) := ⟨Elkies28.K28R070.datum084.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135986 : Fin 149155) 152219
    Elkies28.K28R070.datum084.translatedRoot Elkies28.K28R070.datum085.translatedRoot Elkies28.K28R070.datum086.translatedRoot
    Elkies28.K28R070.datum084.exponent Elkies28.K28R070.datum085.exponent Elkies28.K28R070.datum086.exponent
    Elkies28.K28R070.datum084.root Elkies28.K28R070.datum085.root Elkies28.K28R070.datum086.root
    14101 14102 14103
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum084 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum084 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum085 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum085 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum085 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14102, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum086 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum086 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14103, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135986) =
      [(14101, 2), (14102, 2), (14103, 2)])

/-- Fully split scalar CSR row 135987, above 152231. -/
theorem row_135987 : ordinaryPi (FullData.A.row (135987 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152231) := ⟨Elkies28.K28R070.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135987 : Fin 149155) 152231
    Elkies28.K28R070.datum087.translatedRoot Elkies28.K28R070.datum088.translatedRoot Elkies28.K28R070.datum089.translatedRoot
    Elkies28.K28R070.datum087.exponent Elkies28.K28R070.datum088.exponent Elkies28.K28R070.datum089.exponent
    Elkies28.K28R070.datum087.root Elkies28.K28R070.datum088.root Elkies28.K28R070.datum089.root
    14104 14105 14106
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum087 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum087 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14104, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum088 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum088 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum089 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum089 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum089 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14106, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135987) =
      [(14104, 2), (14105, 2), (14106, 2)])

/-- Fully split scalar CSR row 135988, above 152239. -/
theorem row_135988 : ordinaryPi (FullData.A.row (135988 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152239) := ⟨Elkies28.K28R070.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135988 : Fin 149155) 152239
    Elkies28.K28R070.datum090.translatedRoot Elkies28.K28R070.datum091.translatedRoot Elkies28.K28R070.datum092.translatedRoot
    Elkies28.K28R070.datum090.exponent Elkies28.K28R070.datum091.exponent Elkies28.K28R070.datum092.exponent
    Elkies28.K28R070.datum090.root Elkies28.K28R070.datum091.root Elkies28.K28R070.datum092.root
    14107 14108 14109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum090 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum090 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum090 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum091 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum091 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum091 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum092 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum092 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135988) =
      [(14107, 2), (14108, 2), (14109, 2)])

/-- Fully split scalar CSR row 135989, above 152249. -/
theorem row_135989 : ordinaryPi (FullData.A.row (135989 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152249) := ⟨Elkies28.K28R070.datum093.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135989 : Fin 149155) 152249
    Elkies28.K28R070.datum093.translatedRoot Elkies28.K28R070.datum094.translatedRoot Elkies28.K28R070.datum095.translatedRoot
    Elkies28.K28R070.datum093.exponent Elkies28.K28R070.datum094.exponent Elkies28.K28R070.datum095.exponent
    Elkies28.K28R070.datum093.root Elkies28.K28R070.datum094.root Elkies28.K28R070.datum095.root
    14110 14111 14112
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum093 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum093 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14110, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum094 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum094 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14111, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum095 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum095 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14112, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135989) =
      [(14110, 2), (14111, 2), (14112, 2)])

/-- Fully split scalar CSR row 135990, above 152377. -/
theorem row_135990 : ordinaryPi (FullData.A.row (135990 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152377) := ⟨Elkies28.K28R070.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135990 : Fin 149155) 152377
    Elkies28.K28R070.datum099.translatedRoot Elkies28.K28R070.datum100.translatedRoot Elkies28.K28R070.datum101.translatedRoot
    Elkies28.K28R070.datum099.exponent Elkies28.K28R070.datum100.exponent Elkies28.K28R070.datum101.exponent
    Elkies28.K28R070.datum099.root Elkies28.K28R070.datum100.root Elkies28.K28R070.datum101.root
    14116 14117 14118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum099 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum099 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum099 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum100 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum100 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum100 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum101 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum101 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum101 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135990) =
      [(14116, 2), (14117, 2), (14118, 2)])

/-- Fully split scalar CSR row 135991, above 152389. -/
theorem row_135991 : ordinaryPi (FullData.A.row (135991 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152389) := ⟨Elkies28.K28R070.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135991 : Fin 149155) 152389
    Elkies28.K28R070.datum103.translatedRoot Elkies28.K28R070.datum104.translatedRoot Elkies28.K28R070.datum105.translatedRoot
    Elkies28.K28R070.datum103.exponent Elkies28.K28R070.datum104.exponent Elkies28.K28R070.datum105.exponent
    Elkies28.K28R070.datum103.root Elkies28.K28R070.datum104.root Elkies28.K28R070.datum105.root
    14120 14121 14122
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum103 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum103 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14120, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum104 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum104 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14121, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum105 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum105 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14122, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135991) =
      [(14120, 2), (14121, 2), (14122, 2)])

/-- Fully split scalar CSR row 135992, above 152419. -/
theorem row_135992 : ordinaryPi (FullData.A.row (135992 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152419) := ⟨Elkies28.K28R070.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135992 : Fin 149155) 152419
    Elkies28.K28R070.datum108.translatedRoot Elkies28.K28R070.datum109.translatedRoot Elkies28.K28R070.datum110.translatedRoot
    Elkies28.K28R070.datum108.exponent Elkies28.K28R070.datum109.exponent Elkies28.K28R070.datum110.exponent
    Elkies28.K28R070.datum108.root Elkies28.K28R070.datum109.root Elkies28.K28R070.datum110.root
    14125 14126 14127
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum108 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum108 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14125, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum109 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum109 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum109 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14126, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum110 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum110 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum110 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14127, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135992) =
      [(14125, 2), (14126, 2), (14127, 2)])

/-- Fully split scalar CSR row 135993, above 152429. -/
theorem row_135993 : ordinaryPi (FullData.A.row (135993 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152429) := ⟨Elkies28.K28R070.datum111.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135993 : Fin 149155) 152429
    Elkies28.K28R070.datum111.translatedRoot Elkies28.K28R070.datum112.translatedRoot Elkies28.K28R070.datum113.translatedRoot
    Elkies28.K28R070.datum111.exponent Elkies28.K28R070.datum112.exponent Elkies28.K28R070.datum113.exponent
    Elkies28.K28R070.datum111.root Elkies28.K28R070.datum112.root Elkies28.K28R070.datum113.root
    14128 14129 14130
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum111 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum111 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum111 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum112 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum112 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum112 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14129, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum113 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum113 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14130, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135993) =
      [(14128, 2), (14129, 2), (14130, 2)])

/-- Fully split scalar CSR row 135994, above 152533. -/
theorem row_135994 : ordinaryPi (FullData.A.row (135994 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152533) := ⟨Elkies28.K28R070.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135994 : Fin 149155) 152533
    Elkies28.K28R070.datum119.translatedRoot Elkies28.K28R070.datum120.translatedRoot Elkies28.K28R070.datum121.translatedRoot
    Elkies28.K28R070.datum119.exponent Elkies28.K28R070.datum120.exponent Elkies28.K28R070.datum121.exponent
    Elkies28.K28R070.datum119.root Elkies28.K28R070.datum120.root Elkies28.K28R070.datum121.root
    14136 14137 14138
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum119 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum119 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum119 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14136, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum120 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum120 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum120 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14137, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum121 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum121 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum121 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14138, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135994) =
      [(14136, 2), (14137, 2), (14138, 2)])

/-- Fully split scalar CSR row 135995, above 152723. -/
theorem row_135995 : ordinaryPi (FullData.A.row (135995 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152723) := ⟨Elkies28.K28R070.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135995 : Fin 149155) 152723
    Elkies28.K28R070.datum129.translatedRoot Elkies28.K28R070.datum130.translatedRoot Elkies28.K28R070.datum131.translatedRoot
    Elkies28.K28R070.datum129.exponent Elkies28.K28R070.datum130.exponent Elkies28.K28R070.datum131.exponent
    Elkies28.K28R070.datum129.root Elkies28.K28R070.datum130.root Elkies28.K28R070.datum131.root
    14146 14147 14148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum129 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum129 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum130 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum130 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum131 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum131 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum131 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135995) =
      [(14146, 2), (14147, 2), (14148, 2)])

/-- Fully split scalar CSR row 135996, above 152729. -/
theorem row_135996 : ordinaryPi (FullData.A.row (135996 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152729) := ⟨Elkies28.K28R070.datum132.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135996 : Fin 149155) 152729
    Elkies28.K28R070.datum132.translatedRoot Elkies28.K28R070.datum133.translatedRoot Elkies28.K28R070.datum134.translatedRoot
    Elkies28.K28R070.datum132.exponent Elkies28.K28R070.datum133.exponent Elkies28.K28R070.datum134.exponent
    Elkies28.K28R070.datum132.root Elkies28.K28R070.datum133.root Elkies28.K28R070.datum134.root
    14149 14150 14151
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum132 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum132 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum132 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14149, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum133 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum133 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum133 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14150, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum134 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum134 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum134 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14151, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135996) =
      [(14149, 2), (14150, 2), (14151, 2)])

/-- Fully split scalar CSR row 135997, above 152777. -/
theorem row_135997 : ordinaryPi (FullData.A.row (135997 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152777) := ⟨Elkies28.K28R070.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135997 : Fin 149155) 152777
    Elkies28.K28R070.datum136.translatedRoot Elkies28.K28R070.datum137.translatedRoot Elkies28.K28R070.datum138.translatedRoot
    Elkies28.K28R070.datum136.exponent Elkies28.K28R070.datum137.exponent Elkies28.K28R070.datum138.exponent
    Elkies28.K28R070.datum136.root Elkies28.K28R070.datum137.root Elkies28.K28R070.datum138.root
    14153 14154 14155
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum136 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum136 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum136 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14153, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum137 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum137 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum137 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14154, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum138 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum138 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum138 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14155, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135997) =
      [(14153, 2), (14154, 2), (14155, 2)])

/-- Fully split scalar CSR row 135998, above 152809. -/
theorem row_135998 : ordinaryPi (FullData.A.row (135998 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152809) := ⟨Elkies28.K28R070.datum139.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135998 : Fin 149155) 152809
    Elkies28.K28R070.datum139.translatedRoot Elkies28.K28R070.datum140.translatedRoot Elkies28.K28R070.datum141.translatedRoot
    Elkies28.K28R070.datum139.exponent Elkies28.K28R070.datum140.exponent Elkies28.K28R070.datum141.exponent
    Elkies28.K28R070.datum139.root Elkies28.K28R070.datum140.root Elkies28.K28R070.datum141.root
    14156 14157 14158
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum139 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum139 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum139 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum140 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum140 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum140 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14157, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum141 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum141 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum141 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14158, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135998) =
      [(14156, 2), (14157, 2), (14158, 2)])

/-- Fully split scalar CSR row 135999, above 152839. -/
theorem row_135999 : ordinaryPi (FullData.A.row (135999 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152839) := ⟨Elkies28.K28R070.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (135999 : Fin 149155) 152839
    Elkies28.K28R070.datum146.translatedRoot Elkies28.K28R070.datum147.translatedRoot Elkies28.K28R070.datum148.translatedRoot
    Elkies28.K28R070.datum146.exponent Elkies28.K28R070.datum147.exponent Elkies28.K28R070.datum148.exponent
    Elkies28.K28R070.datum146.root Elkies28.K28R070.datum147.root Elkies28.K28R070.datum148.root
    14163 14164 14165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum146 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum146 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum146 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum147 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum147 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum147 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum148 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum148 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 135999) =
      [(14163, 2), (14164, 2), (14165, 2)])

/-- Fully split scalar CSR row 136000, above 152989. -/
theorem row_136000 : ordinaryPi (FullData.A.row (136000 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 152989) := ⟨Elkies28.K28R070.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136000 : Fin 149155) 152989
    Elkies28.K28R070.datum157.translatedRoot Elkies28.K28R070.datum158.translatedRoot Elkies28.K28R070.datum159.translatedRoot
    Elkies28.K28R070.datum157.exponent Elkies28.K28R070.datum158.exponent Elkies28.K28R070.datum159.exponent
    Elkies28.K28R070.datum157.root Elkies28.K28R070.datum158.root Elkies28.K28R070.datum159.root
    14174 14175 14176
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum157 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum157 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14174, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum158 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum158 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14175, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum159 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum159 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14176, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136000) =
      [(14174, 2), (14175, 2), (14176, 2)])

/-- Fully split scalar CSR row 136001, above 153001. -/
theorem row_136001 : ordinaryPi (FullData.A.row (136001 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153001) := ⟨Elkies28.K28R070.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136001 : Fin 149155) 153001
    Elkies28.K28R070.datum161.translatedRoot Elkies28.K28R070.datum162.translatedRoot Elkies28.K28R070.datum163.translatedRoot
    Elkies28.K28R070.datum161.exponent Elkies28.K28R070.datum162.exponent Elkies28.K28R070.datum163.exponent
    Elkies28.K28R070.datum161.root Elkies28.K28R070.datum162.root Elkies28.K28R070.datum163.root
    14178 14179 14180
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum161 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum161 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum162 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum162 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14179, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum163 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum163 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14180, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136001) =
      [(14178, 2), (14179, 2), (14180, 2)])

/-- Fully split scalar CSR row 136002, above 153073. -/
theorem row_136002 : ordinaryPi (FullData.A.row (136002 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153073) := ⟨Elkies28.K28R070.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136002 : Fin 149155) 153073
    Elkies28.K28R070.datum167.translatedRoot Elkies28.K28R070.datum168.translatedRoot Elkies28.K28R070.datum169.translatedRoot
    Elkies28.K28R070.datum167.exponent Elkies28.K28R070.datum168.exponent Elkies28.K28R070.datum169.exponent
    Elkies28.K28R070.datum167.root Elkies28.K28R070.datum168.root Elkies28.K28R070.datum169.root
    14184 14185 14186
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum167 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum167 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum168 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum168 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14185, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum169 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum169 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14186, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136002) =
      [(14184, 2), (14185, 2), (14186, 2)])

/-- Fully split scalar CSR row 136003, above 153133. -/
theorem row_136003 : ordinaryPi (FullData.A.row (136003 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153133) := ⟨Elkies28.K28R070.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136003 : Fin 149155) 153133
    Elkies28.K28R070.datum173.translatedRoot Elkies28.K28R070.datum174.translatedRoot Elkies28.K28R070.datum175.translatedRoot
    Elkies28.K28R070.datum173.exponent Elkies28.K28R070.datum174.exponent Elkies28.K28R070.datum175.exponent
    Elkies28.K28R070.datum173.root Elkies28.K28R070.datum174.root Elkies28.K28R070.datum175.root
    14190 14191 14192
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum173 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum173 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14190, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum174 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum174 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14191, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum175 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum175 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14192, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136003) =
      [(14190, 2), (14191, 2), (14192, 2)])

/-- Fully split scalar CSR row 136004, above 153271. -/
theorem row_136004 : ordinaryPi (FullData.A.row (136004 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153271) := ⟨Elkies28.K28R070.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136004 : Fin 149155) 153271
    Elkies28.K28R070.datum179.translatedRoot Elkies28.K28R070.datum180.translatedRoot Elkies28.K28R070.datum181.translatedRoot
    Elkies28.K28R070.datum179.exponent Elkies28.K28R070.datum180.exponent Elkies28.K28R070.datum181.exponent
    Elkies28.K28R070.datum179.root Elkies28.K28R070.datum180.root Elkies28.K28R070.datum181.root
    14196 14197 14198
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum179 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum179 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum180 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum180 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14197, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum181 ∈ Elkies28.K28C070.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum181 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14198, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136004) =
      [(14196, 2), (14197, 2), (14198, 2)])

/-- Fully split scalar CSR row 136005, above 153353. -/
theorem row_136005 : ordinaryPi (FullData.A.row (136005 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153353) := ⟨Elkies28.K28R070.datum184.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136005 : Fin 149155) 153353
    Elkies28.K28R070.datum184.translatedRoot Elkies28.K28R070.datum185.translatedRoot Elkies28.K28R070.datum186.translatedRoot
    Elkies28.K28R070.datum184.exponent Elkies28.K28R070.datum185.exponent Elkies28.K28R070.datum186.exponent
    Elkies28.K28R070.datum184.root Elkies28.K28R070.datum185.root Elkies28.K28R070.datum186.root
    14201 14202 14203
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum184 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum184 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum184 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14201, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum185 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum185 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum185 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum186 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum186 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum186 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14203, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136005) =
      [(14201, 2), (14202, 2), (14203, 2)])

/-- Fully split scalar CSR row 136006, above 153443. -/
theorem row_136006 : ordinaryPi (FullData.A.row (136006 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153443) := ⟨Elkies28.K28R070.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136006 : Fin 149155) 153443
    Elkies28.K28R070.datum193.translatedRoot Elkies28.K28R070.datum194.translatedRoot Elkies28.K28R070.datum195.translatedRoot
    Elkies28.K28R070.datum193.exponent Elkies28.K28R070.datum194.exponent Elkies28.K28R070.datum195.exponent
    Elkies28.K28R070.datum193.root Elkies28.K28R070.datum194.root Elkies28.K28R070.datum195.root
    14210 14211 14212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum193 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum193 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum193 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum194 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum194 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum194 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum195 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum195 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum195 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136006) =
      [(14210, 2), (14211, 2), (14212, 2)])

/-- Fully split scalar CSR row 136007, above 153457. -/
theorem row_136007 : ordinaryPi (FullData.A.row (136007 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153457) := ⟨Elkies28.K28R070.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136007 : Fin 149155) 153457
    Elkies28.K28R070.datum196.translatedRoot Elkies28.K28R070.datum197.translatedRoot Elkies28.K28R070.datum198.translatedRoot
    Elkies28.K28R070.datum196.exponent Elkies28.K28R070.datum197.exponent Elkies28.K28R070.datum198.exponent
    Elkies28.K28R070.datum196.root Elkies28.K28R070.datum197.root Elkies28.K28R070.datum198.root
    14213 14214 14215
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum196 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum196 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14213, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum197 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum197 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum198 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum198 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14215, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136007) =
      [(14213, 2), (14214, 2), (14215, 2)])

/-- Fully split scalar CSR row 136008, above 153469. -/
theorem row_136008 : ordinaryPi (FullData.A.row (136008 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153469) := ⟨Elkies28.K28R070.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136008 : Fin 149155) 153469
    Elkies28.K28R070.datum199.translatedRoot Elkies28.K28R071.datum000.translatedRoot Elkies28.K28R071.datum001.translatedRoot
    Elkies28.K28R070.datum199.exponent Elkies28.K28R071.datum000.exponent Elkies28.K28R071.datum001.exponent
    Elkies28.K28R070.datum199.root Elkies28.K28R071.datum000.root Elkies28.K28R071.datum001.root
    14216 14217 14218
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum199 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum199 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14216, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum000 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum000 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14217, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum001 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum001 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14218, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136008) =
      [(14216, 2), (14217, 2), (14218, 2)])

/-- Fully split scalar CSR row 136009, above 153487. -/
theorem row_136009 : ordinaryPi (FullData.A.row (136009 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153487) := ⟨Elkies28.K28R071.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136009 : Fin 149155) 153487
    Elkies28.K28R071.datum002.translatedRoot Elkies28.K28R071.datum003.translatedRoot Elkies28.K28R071.datum004.translatedRoot
    Elkies28.K28R071.datum002.exponent Elkies28.K28R071.datum003.exponent Elkies28.K28R071.datum004.exponent
    Elkies28.K28R071.datum002.root Elkies28.K28R071.datum003.root Elkies28.K28R071.datum004.root
    14219 14220 14221
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum002 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum002 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum002 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum003 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum003 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum003 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14220, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum004 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum004 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14221, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136009) =
      [(14219, 2), (14220, 2), (14221, 2)])

/-- Fully split scalar CSR row 136010, above 153533. -/
theorem row_136010 : ordinaryPi (FullData.A.row (136010 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153533) := ⟨Elkies28.K28R071.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136010 : Fin 149155) 153533
    Elkies28.K28R071.datum009.translatedRoot Elkies28.K28R071.datum010.translatedRoot Elkies28.K28R071.datum011.translatedRoot
    Elkies28.K28R071.datum009.exponent Elkies28.K28R071.datum010.exponent Elkies28.K28R071.datum011.exponent
    Elkies28.K28R071.datum009.root Elkies28.K28R071.datum010.root Elkies28.K28R071.datum011.root
    14226 14227 14228
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum009 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum009 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum010 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum010 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14227, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum011 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum011 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14228, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136010) =
      [(14226, 2), (14227, 2), (14228, 2)])

/-- Fully split scalar CSR row 136011, above 153689. -/
theorem row_136011 : ordinaryPi (FullData.A.row (136011 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153689) := ⟨Elkies28.K28R071.datum017.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136011 : Fin 149155) 153689
    Elkies28.K28R071.datum017.translatedRoot Elkies28.K28R071.datum018.translatedRoot Elkies28.K28R071.datum019.translatedRoot
    Elkies28.K28R071.datum017.exponent Elkies28.K28R071.datum018.exponent Elkies28.K28R071.datum019.exponent
    Elkies28.K28R071.datum017.root Elkies28.K28R071.datum018.root Elkies28.K28R071.datum019.root
    14234 14235 14236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum017 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum017 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum017 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum018 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum018 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum018 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum019 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum019 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136011) =
      [(14234, 2), (14235, 2), (14236, 2)])

/-- Fully split scalar CSR row 136012, above 153913. -/
theorem row_136012 : ordinaryPi (FullData.A.row (136012 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153913) := ⟨Elkies28.K28R071.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136012 : Fin 149155) 153913
    Elkies28.K28R071.datum032.translatedRoot Elkies28.K28R071.datum033.translatedRoot Elkies28.K28R071.datum034.translatedRoot
    Elkies28.K28R071.datum032.exponent Elkies28.K28R071.datum033.exponent Elkies28.K28R071.datum034.exponent
    Elkies28.K28R071.datum032.root Elkies28.K28R071.datum033.root Elkies28.K28R071.datum034.root
    14249 14250 14251
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum032 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum032 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14249, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum033 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum033 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum034 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum034 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14251, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136012) =
      [(14249, 2), (14250, 2), (14251, 2)])

/-- Fully split scalar CSR row 136013, above 153949. -/
theorem row_136013 : ordinaryPi (FullData.A.row (136013 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 153949) := ⟨Elkies28.K28R071.datum037.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136013 : Fin 149155) 153949
    Elkies28.K28R071.datum037.translatedRoot Elkies28.K28R071.datum038.translatedRoot Elkies28.K28R071.datum039.translatedRoot
    Elkies28.K28R071.datum037.exponent Elkies28.K28R071.datum038.exponent Elkies28.K28R071.datum039.exponent
    Elkies28.K28R071.datum037.root Elkies28.K28R071.datum038.root Elkies28.K28R071.datum039.root
    14254 14255 14256
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum037 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum037 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum037 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14254, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum038 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum038 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum038 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14255, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum039 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum039 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14256, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136013) =
      [(14254, 2), (14255, 2), (14256, 2)])

/-- Fully split scalar CSR row 136014, above 154181. -/
theorem row_136014 : ordinaryPi (FullData.A.row (136014 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154181) := ⟨Elkies28.K28R071.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136014 : Fin 149155) 154181
    Elkies28.K28R071.datum053.translatedRoot Elkies28.K28R071.datum054.translatedRoot Elkies28.K28R071.datum055.translatedRoot
    Elkies28.K28R071.datum053.exponent Elkies28.K28R071.datum054.exponent Elkies28.K28R071.datum055.exponent
    Elkies28.K28R071.datum053.root Elkies28.K28R071.datum054.root Elkies28.K28R071.datum055.root
    14270 14271 14272
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum053 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum053 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum053 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14270, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum054 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum054 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum054 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14271, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum055 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum055 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum055 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14272, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136014) =
      [(14270, 2), (14271, 2), (14272, 2)])

/-- Fully split scalar CSR row 136015, above 154183. -/
theorem row_136015 : ordinaryPi (FullData.A.row (136015 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154183) := ⟨Elkies28.K28R071.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136015 : Fin 149155) 154183
    Elkies28.K28R071.datum056.translatedRoot Elkies28.K28R071.datum057.translatedRoot Elkies28.K28R071.datum058.translatedRoot
    Elkies28.K28R071.datum056.exponent Elkies28.K28R071.datum057.exponent Elkies28.K28R071.datum058.exponent
    Elkies28.K28R071.datum056.root Elkies28.K28R071.datum057.root Elkies28.K28R071.datum058.root
    14273 14274 14275
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum056 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum056 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum056 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14273, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum057 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum057 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum057 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14274, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum058 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum058 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum058 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14275, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136015) =
      [(14273, 2), (14274, 2), (14275, 2)])

/-- Fully split scalar CSR row 136016, above 154279. -/
theorem row_136016 : ordinaryPi (FullData.A.row (136016 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154279) := ⟨Elkies28.K28R071.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136016 : Fin 149155) 154279
    Elkies28.K28R071.datum061.translatedRoot Elkies28.K28R071.datum062.translatedRoot Elkies28.K28R071.datum063.translatedRoot
    Elkies28.K28R071.datum061.exponent Elkies28.K28R071.datum062.exponent Elkies28.K28R071.datum063.exponent
    Elkies28.K28R071.datum061.root Elkies28.K28R071.datum062.root Elkies28.K28R071.datum063.root
    14278 14279 14280
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum061 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum061 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum061 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14278, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum062 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum062 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum062 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14279, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum063 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum063 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum063 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14280, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136016) =
      [(14278, 2), (14279, 2), (14280, 2)])

/-- Fully split scalar CSR row 136017, above 154667. -/
theorem row_136017 : ordinaryPi (FullData.A.row (136017 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154667) := ⟨Elkies28.K28R071.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136017 : Fin 149155) 154667
    Elkies28.K28R071.datum082.translatedRoot Elkies28.K28R071.datum083.translatedRoot Elkies28.K28R071.datum084.translatedRoot
    Elkies28.K28R071.datum082.exponent Elkies28.K28R071.datum083.exponent Elkies28.K28R071.datum084.exponent
    Elkies28.K28R071.datum082.root Elkies28.K28R071.datum083.root Elkies28.K28R071.datum084.root
    14299 14300 14301
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum082 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum082 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum082 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14299, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum083 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum083 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum083 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14300, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum084 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum084 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum084 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14301, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136017) =
      [(14299, 2), (14300, 2), (14301, 2)])

/-- Fully split scalar CSR row 136018, above 154681. -/
theorem row_136018 : ordinaryPi (FullData.A.row (136018 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154681) := ⟨Elkies28.K28R071.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136018 : Fin 149155) 154681
    Elkies28.K28R071.datum086.translatedRoot Elkies28.K28R071.datum087.translatedRoot Elkies28.K28R071.datum088.translatedRoot
    Elkies28.K28R071.datum086.exponent Elkies28.K28R071.datum087.exponent Elkies28.K28R071.datum088.exponent
    Elkies28.K28R071.datum086.root Elkies28.K28R071.datum087.root Elkies28.K28R071.datum088.root
    14303 14304 14305
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum086 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum086 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum086 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14303, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum087 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum087 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum087 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14304, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum088 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum088 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum088 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14305, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136018) =
      [(14303, 2), (14304, 2), (14305, 2)])

/-- Fully split scalar CSR row 136019, above 154747. -/
theorem row_136019 : ordinaryPi (FullData.A.row (136019 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154747) := ⟨Elkies28.K28R071.datum092.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136019 : Fin 149155) 154747
    Elkies28.K28R071.datum092.translatedRoot Elkies28.K28R071.datum093.translatedRoot Elkies28.K28R071.datum094.translatedRoot
    Elkies28.K28R071.datum092.exponent Elkies28.K28R071.datum093.exponent Elkies28.K28R071.datum094.exponent
    Elkies28.K28R071.datum092.root Elkies28.K28R071.datum093.root Elkies28.K28R071.datum094.root
    14309 14310 14311
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum092 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum092 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum092 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum093 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum093 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum093 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14310, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum094 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum094 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum094 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14311, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136019) =
      [(14309, 2), (14310, 2), (14311, 2)])

/-- Fully split scalar CSR row 136020, above 154753. -/
theorem row_136020 : ordinaryPi (FullData.A.row (136020 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154753) := ⟨Elkies28.K28R071.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136020 : Fin 149155) 154753
    Elkies28.K28R071.datum095.translatedRoot Elkies28.K28R071.datum096.translatedRoot Elkies28.K28R071.datum097.translatedRoot
    Elkies28.K28R071.datum095.exponent Elkies28.K28R071.datum096.exponent Elkies28.K28R071.datum097.exponent
    Elkies28.K28R071.datum095.root Elkies28.K28R071.datum096.root Elkies28.K28R071.datum097.root
    14312 14313 14314
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum095 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum095 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum095 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14312, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum096 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum096 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum096 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14313, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum097 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum097 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum097 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14314, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136020) =
      [(14312, 2), (14313, 2), (14314, 2)])

/-- Fully split scalar CSR row 136021, above 154873. -/
theorem row_136021 : ordinaryPi (FullData.A.row (136021 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154873) := ⟨Elkies28.K28R071.datum103.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136021 : Fin 149155) 154873
    Elkies28.K28R071.datum103.translatedRoot Elkies28.K28R071.datum104.translatedRoot Elkies28.K28R071.datum105.translatedRoot
    Elkies28.K28R071.datum103.exponent Elkies28.K28R071.datum104.exponent Elkies28.K28R071.datum105.exponent
    Elkies28.K28R071.datum103.root Elkies28.K28R071.datum104.root Elkies28.K28R071.datum105.root
    14320 14321 14322
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum103 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum103 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum103 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14320, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum104 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum104 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum104 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum104 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum104 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum105 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum105 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum105 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum105 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum105 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14322, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136021) =
      [(14320, 2), (14321, 2), (14322, 2)])

/-- Fully split scalar CSR row 136022, above 154883. -/
theorem row_136022 : ordinaryPi (FullData.A.row (136022 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154883) := ⟨Elkies28.K28R071.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136022 : Fin 149155) 154883
    Elkies28.K28R071.datum106.translatedRoot Elkies28.K28R071.datum107.translatedRoot Elkies28.K28R071.datum108.translatedRoot
    Elkies28.K28R071.datum106.exponent Elkies28.K28R071.datum107.exponent Elkies28.K28R071.datum108.exponent
    Elkies28.K28R071.datum106.root Elkies28.K28R071.datum107.root Elkies28.K28R071.datum108.root
    14323 14324 14325
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum106 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum106 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum106 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14323, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum107 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum107 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum107 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14324, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum108 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum108 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum108 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14325, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136022) =
      [(14323, 2), (14324, 2), (14325, 2)])

/-- Fully split scalar CSR row 136023, above 154981. -/
theorem row_136023 : ordinaryPi (FullData.A.row (136023 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154981) := ⟨Elkies28.K28R071.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136023 : Fin 149155) 154981
    Elkies28.K28R071.datum113.translatedRoot Elkies28.K28R071.datum114.translatedRoot Elkies28.K28R071.datum115.translatedRoot
    Elkies28.K28R071.datum113.exponent Elkies28.K28R071.datum114.exponent Elkies28.K28R071.datum115.exponent
    Elkies28.K28R071.datum113.root Elkies28.K28R071.datum114.root Elkies28.K28R071.datum115.root
    14330 14331 14332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum113 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum113 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum113 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum114 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum114 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum114 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum115 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum115 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum115 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136023) =
      [(14330, 2), (14331, 2), (14332, 2)])

/-- Fully split scalar CSR row 136024, above 154991. -/
theorem row_136024 : ordinaryPi (FullData.A.row (136024 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 154991) := ⟨Elkies28.K28R071.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136024 : Fin 149155) 154991
    Elkies28.K28R071.datum116.translatedRoot Elkies28.K28R071.datum117.translatedRoot Elkies28.K28R071.datum118.translatedRoot
    Elkies28.K28R071.datum116.exponent Elkies28.K28R071.datum117.exponent Elkies28.K28R071.datum118.exponent
    Elkies28.K28R071.datum116.root Elkies28.K28R071.datum117.root Elkies28.K28R071.datum118.root
    14333 14334 14335
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum116 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum116 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum116 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14333, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum117 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum117 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum117 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum118 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum118 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum118 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14335, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136024) =
      [(14333, 2), (14334, 2), (14335, 2)])

/-- Fully split scalar CSR row 136025, above 155069. -/
theorem row_136025 : ordinaryPi (FullData.A.row (136025 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155069) := ⟨Elkies28.K28R071.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136025 : Fin 149155) 155069
    Elkies28.K28R071.datum124.translatedRoot Elkies28.K28R071.datum125.translatedRoot Elkies28.K28R071.datum126.translatedRoot
    Elkies28.K28R071.datum124.exponent Elkies28.K28R071.datum125.exponent Elkies28.K28R071.datum126.exponent
    Elkies28.K28R071.datum124.root Elkies28.K28R071.datum125.root Elkies28.K28R071.datum126.root
    14341 14342 14343
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum124 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum124 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum124 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14341, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum125 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum125 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum125 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14342, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum126 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum126 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum126 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14343, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136025) =
      [(14341, 2), (14342, 2), (14343, 2)])

/-- Fully split scalar CSR row 136026, above 155087. -/
theorem row_136026 : ordinaryPi (FullData.A.row (136026 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155087) := ⟨Elkies28.K28R071.datum128.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136026 : Fin 149155) 155087
    Elkies28.K28R071.datum128.translatedRoot Elkies28.K28R071.datum129.translatedRoot Elkies28.K28R071.datum130.translatedRoot
    Elkies28.K28R071.datum128.exponent Elkies28.K28R071.datum129.exponent Elkies28.K28R071.datum130.exponent
    Elkies28.K28R071.datum128.root Elkies28.K28R071.datum129.root Elkies28.K28R071.datum130.root
    14345 14346 14347
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum128 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum128 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum128 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14345, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum129 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum129 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum129 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14346, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum130 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum130 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum130 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14347, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136026) =
      [(14345, 2), (14346, 2), (14347, 2)])

/-- Fully split scalar CSR row 136027, above 155423. -/
theorem row_136027 : ordinaryPi (FullData.A.row (136027 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155423) := ⟨Elkies28.K28R071.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136027 : Fin 149155) 155423
    Elkies28.K28R071.datum148.translatedRoot Elkies28.K28R071.datum149.translatedRoot Elkies28.K28R071.datum150.translatedRoot
    Elkies28.K28R071.datum148.exponent Elkies28.K28R071.datum149.exponent Elkies28.K28R071.datum150.exponent
    Elkies28.K28R071.datum148.root Elkies28.K28R071.datum149.root Elkies28.K28R071.datum150.root
    14365 14366 14367
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum148 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum148 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum148 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum149 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum149 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum149 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14366, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum150 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum150 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum150 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14367, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136027) =
      [(14365, 2), (14366, 2), (14367, 2)])

/-- Fully split scalar CSR row 136028, above 155539. -/
theorem row_136028 : ordinaryPi (FullData.A.row (136028 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155539) := ⟨Elkies28.K28R071.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136028 : Fin 149155) 155539
    Elkies28.K28R071.datum152.translatedRoot Elkies28.K28R071.datum153.translatedRoot Elkies28.K28R071.datum154.translatedRoot
    Elkies28.K28R071.datum152.exponent Elkies28.K28R071.datum153.exponent Elkies28.K28R071.datum154.exponent
    Elkies28.K28R071.datum152.root Elkies28.K28R071.datum153.root Elkies28.K28R071.datum154.root
    14369 14370 14371
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum152 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum152 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum152 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14369, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum153 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum153 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum153 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14370, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum154 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum154 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum154 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14371, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136028) =
      [(14369, 2), (14370, 2), (14371, 2)])

/-- Fully split scalar CSR row 136029, above 155581. -/
theorem row_136029 : ordinaryPi (FullData.A.row (136029 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155581) := ⟨Elkies28.K28R071.datum157.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136029 : Fin 149155) 155581
    Elkies28.K28R071.datum157.translatedRoot Elkies28.K28R071.datum158.translatedRoot Elkies28.K28R071.datum159.translatedRoot
    Elkies28.K28R071.datum157.exponent Elkies28.K28R071.datum158.exponent Elkies28.K28R071.datum159.exponent
    Elkies28.K28R071.datum157.root Elkies28.K28R071.datum158.root Elkies28.K28R071.datum159.root
    14374 14375 14376
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum157 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum157 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum157 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum158 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum158 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum158 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum158 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum158 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14375, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum159 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum159 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum159 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum159 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum159 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14376, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136029) =
      [(14374, 2), (14375, 2), (14376, 2)])

/-- Fully split scalar CSR row 136030, above 155627. -/
theorem row_136030 : ordinaryPi (FullData.A.row (136030 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155627) := ⟨Elkies28.K28R071.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136030 : Fin 149155) 155627
    Elkies28.K28R071.datum161.translatedRoot Elkies28.K28R071.datum162.translatedRoot Elkies28.K28R071.datum163.translatedRoot
    Elkies28.K28R071.datum161.exponent Elkies28.K28R071.datum162.exponent Elkies28.K28R071.datum163.exponent
    Elkies28.K28R071.datum161.root Elkies28.K28R071.datum162.root Elkies28.K28R071.datum163.root
    14378 14379 14380
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum161 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum161 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum161 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14378, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum162 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum162 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum162 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum163 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum163 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum163 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14380, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136030) =
      [(14378, 2), (14379, 2), (14380, 2)])

/-- Fully split scalar CSR row 136031, above 155717. -/
theorem row_136031 : ordinaryPi (FullData.A.row (136031 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155717) := ⟨Elkies28.K28R071.datum167.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136031 : Fin 149155) 155717
    Elkies28.K28R071.datum167.translatedRoot Elkies28.K28R071.datum168.translatedRoot Elkies28.K28R071.datum169.translatedRoot
    Elkies28.K28R071.datum167.exponent Elkies28.K28R071.datum168.exponent Elkies28.K28R071.datum169.exponent
    Elkies28.K28R071.datum167.root Elkies28.K28R071.datum168.root Elkies28.K28R071.datum169.root
    14384 14385 14386
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum167 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum167 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum167 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14384, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum168 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum168 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum168 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14385, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum169 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum169 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum169 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14386, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136031) =
      [(14384, 2), (14385, 2), (14386, 2)])

/-- Fully split scalar CSR row 136032, above 155719. -/
theorem row_136032 : ordinaryPi (FullData.A.row (136032 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155719) := ⟨Elkies28.K28R071.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136032 : Fin 149155) 155719
    Elkies28.K28R071.datum170.translatedRoot Elkies28.K28R071.datum171.translatedRoot Elkies28.K28R071.datum172.translatedRoot
    Elkies28.K28R071.datum170.exponent Elkies28.K28R071.datum171.exponent Elkies28.K28R071.datum172.exponent
    Elkies28.K28R071.datum170.root Elkies28.K28R071.datum171.root Elkies28.K28R071.datum172.root
    14387 14388 14389
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum170 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum170 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum170 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14387, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum171 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum171 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum171 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14388, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum172 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum172 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum172 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14389, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136032) =
      [(14387, 2), (14388, 2), (14389, 2)])

/-- Fully split scalar CSR row 136033, above 155731. -/
theorem row_136033 : ordinaryPi (FullData.A.row (136033 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155731) := ⟨Elkies28.K28R071.datum173.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136033 : Fin 149155) 155731
    Elkies28.K28R071.datum173.translatedRoot Elkies28.K28R071.datum174.translatedRoot Elkies28.K28R071.datum175.translatedRoot
    Elkies28.K28R071.datum173.exponent Elkies28.K28R071.datum174.exponent Elkies28.K28R071.datum175.exponent
    Elkies28.K28R071.datum173.root Elkies28.K28R071.datum174.root Elkies28.K28R071.datum175.root
    14390 14391 14392
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum173 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum173 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum173 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum174 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum174 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum174 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14391, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum175 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum175 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum175 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14392, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136033) =
      [(14390, 2), (14391, 2), (14392, 2)])

/-- Fully split scalar CSR row 136034, above 155797. -/
theorem row_136034 : ordinaryPi (FullData.A.row (136034 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 155797) := ⟨Elkies28.K28R071.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136034 : Fin 149155) 155797
    Elkies28.K28R071.datum179.translatedRoot Elkies28.K28R071.datum180.translatedRoot Elkies28.K28R071.datum181.translatedRoot
    Elkies28.K28R071.datum179.exponent Elkies28.K28R071.datum180.exponent Elkies28.K28R071.datum181.exponent
    Elkies28.K28R071.datum179.root Elkies28.K28R071.datum180.root Elkies28.K28R071.datum181.root
    14396 14397 14398
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum179 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum179 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum179 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum180 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum180 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum180 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14397, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum181 ∈ Elkies28.K28C071.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum181 ∈ Elkies28.K28T00N008.rawData := by
        rw [Elkies28.K28T00N008.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum181 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hn))))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14398, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136034) =
      [(14396, 2), (14397, 2), (14398, 2)])

/-- Fully split scalar CSR row 136035, above 156127. -/
theorem row_136035 : ordinaryPi (FullData.A.row (136035 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156127) := ⟨Elkies28.K28R071.datum196.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136035 : Fin 149155) 156127
    Elkies28.K28R071.datum196.translatedRoot Elkies28.K28R071.datum197.translatedRoot Elkies28.K28R071.datum198.translatedRoot
    Elkies28.K28R071.datum196.exponent Elkies28.K28R071.datum197.exponent Elkies28.K28R071.datum198.exponent
    Elkies28.K28R071.datum196.root Elkies28.K28R071.datum197.root Elkies28.K28R071.datum198.root
    14413 14414 14415
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum196 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum196 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum196 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14413, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum197 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum197 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum197 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14414, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum198 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum198 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum198 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14415, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136035) =
      [(14413, 2), (14414, 2), (14415, 2)])

/-- Fully split scalar CSR row 136036, above 156131. -/
theorem row_136036 : ordinaryPi (FullData.A.row (136036 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156131) := ⟨Elkies28.K28R071.datum199.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136036 : Fin 149155) 156131
    Elkies28.K28R071.datum199.translatedRoot Elkies28.K28R072.datum000.translatedRoot Elkies28.K28R072.datum001.translatedRoot
    Elkies28.K28R071.datum199.exponent Elkies28.K28R072.datum000.exponent Elkies28.K28R072.datum001.exponent
    Elkies28.K28R071.datum199.root Elkies28.K28R072.datum000.root Elkies28.K28R072.datum001.root
    14416 14417 14418
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum199 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum199 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum199 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R071.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum000 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum000 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum000 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14417, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum001 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum001 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum001 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14418, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136036) =
      [(14416, 2), (14417, 2), (14418, 2)])

/-- Fully split scalar CSR row 136037, above 156227. -/
theorem row_136037 : ordinaryPi (FullData.A.row (136037 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156227) := ⟨Elkies28.K28R072.datum004.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136037 : Fin 149155) 156227
    Elkies28.K28R072.datum004.translatedRoot Elkies28.K28R072.datum005.translatedRoot Elkies28.K28R072.datum006.translatedRoot
    Elkies28.K28R072.datum004.exponent Elkies28.K28R072.datum005.exponent Elkies28.K28R072.datum006.exponent
    Elkies28.K28R072.datum004.root Elkies28.K28R072.datum005.root Elkies28.K28R072.datum006.root
    14421 14422 14423
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum004 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum004 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum004 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14421, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum005 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum005 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum005 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14422, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum006 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum006 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum006 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14423, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136037) =
      [(14421, 2), (14422, 2), (14423, 2)])

/-- Fully split scalar CSR row 136038, above 156241. -/
theorem row_136038 : ordinaryPi (FullData.A.row (136038 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156241) := ⟨Elkies28.K28R072.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136038 : Fin 149155) 156241
    Elkies28.K28R072.datum007.translatedRoot Elkies28.K28R072.datum008.translatedRoot Elkies28.K28R072.datum009.translatedRoot
    Elkies28.K28R072.datum007.exponent Elkies28.K28R072.datum008.exponent Elkies28.K28R072.datum009.exponent
    Elkies28.K28R072.datum007.root Elkies28.K28R072.datum008.root Elkies28.K28R072.datum009.root
    14424 14425 14426
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum007 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum007 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum007 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14424, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum008 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum008 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum008 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14425, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum009 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum009 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum009 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14426, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136038) =
      [(14424, 2), (14425, 2), (14426, 2)])

/-- Fully split scalar CSR row 136039, above 156253. -/
theorem row_136039 : ordinaryPi (FullData.A.row (136039 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156253) := ⟨Elkies28.K28R072.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136039 : Fin 149155) 156253
    Elkies28.K28R072.datum010.translatedRoot Elkies28.K28R072.datum011.translatedRoot Elkies28.K28R072.datum012.translatedRoot
    Elkies28.K28R072.datum010.exponent Elkies28.K28R072.datum011.exponent Elkies28.K28R072.datum012.exponent
    Elkies28.K28R072.datum010.root Elkies28.K28R072.datum011.root Elkies28.K28R072.datum012.root
    14427 14428 14429
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum010 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum010 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum010 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum011 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum011 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum011 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14428, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum012 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum012 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum012 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14429, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136039) =
      [(14427, 2), (14428, 2), (14429, 2)])

/-- Fully split scalar CSR row 136040, above 156269. -/
theorem row_136040 : ordinaryPi (FullData.A.row (136040 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156269) := ⟨Elkies28.K28R072.datum013.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136040 : Fin 149155) 156269
    Elkies28.K28R072.datum013.translatedRoot Elkies28.K28R072.datum014.translatedRoot Elkies28.K28R072.datum015.translatedRoot
    Elkies28.K28R072.datum013.exponent Elkies28.K28R072.datum014.exponent Elkies28.K28R072.datum015.exponent
    Elkies28.K28R072.datum013.root Elkies28.K28R072.datum014.root Elkies28.K28R072.datum015.root
    14430 14431 14432
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum013 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum013 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum013 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum013 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum013 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14430, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum014 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum014 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum014 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14431, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum015 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum015 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum015 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14432, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136040) =
      [(14430, 2), (14431, 2), (14432, 2)])

/-- Fully split scalar CSR row 136041, above 156361. -/
theorem row_136041 : ordinaryPi (FullData.A.row (136041 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156361) := ⟨Elkies28.K28R072.datum019.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136041 : Fin 149155) 156361
    Elkies28.K28R072.datum019.translatedRoot Elkies28.K28R072.datum020.translatedRoot Elkies28.K28R072.datum021.translatedRoot
    Elkies28.K28R072.datum019.exponent Elkies28.K28R072.datum020.exponent Elkies28.K28R072.datum021.exponent
    Elkies28.K28R072.datum019.root Elkies28.K28R072.datum020.root Elkies28.K28R072.datum021.root
    14436 14437 14438
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum019 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum019 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum019 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum019 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum019 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14436, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum020 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum020 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum020 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum020 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum020 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14437, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum021 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum021 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum021 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14438, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136041) =
      [(14436, 2), (14437, 2), (14438, 2)])

/-- Fully split scalar CSR row 136042, above 156491. -/
theorem row_136042 : ordinaryPi (FullData.A.row (136042 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156491) := ⟨Elkies28.K28R072.datum025.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136042 : Fin 149155) 156491
    Elkies28.K28R072.datum025.translatedRoot Elkies28.K28R072.datum026.translatedRoot Elkies28.K28R072.datum027.translatedRoot
    Elkies28.K28R072.datum025.exponent Elkies28.K28R072.datum026.exponent Elkies28.K28R072.datum027.exponent
    Elkies28.K28R072.datum025.root Elkies28.K28R072.datum026.root Elkies28.K28R072.datum027.root
    14442 14443 14444
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum025 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum025 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum025 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum025 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum025 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14442, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum026 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum026 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum026 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum026 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum026 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14443, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum027 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum027 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum027 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14444, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136042) =
      [(14442, 2), (14443, 2), (14444, 2)])

/-- Fully split scalar CSR row 136043, above 156593. -/
theorem row_136043 : ordinaryPi (FullData.A.row (136043 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156593) := ⟨Elkies28.K28R072.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136043 : Fin 149155) 156593
    Elkies28.K28R072.datum032.translatedRoot Elkies28.K28R072.datum033.translatedRoot Elkies28.K28R072.datum034.translatedRoot
    Elkies28.K28R072.datum032.exponent Elkies28.K28R072.datum033.exponent Elkies28.K28R072.datum034.exponent
    Elkies28.K28R072.datum032.root Elkies28.K28R072.datum033.root Elkies28.K28R072.datum034.root
    14449 14450 14451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum032 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum032 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum032 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum033 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum033 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum033 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum034 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum034 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum034 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136043) =
      [(14449, 2), (14450, 2), (14451, 2)])

/-- Fully split scalar CSR row 136044, above 156659. -/
theorem row_136044 : ordinaryPi (FullData.A.row (136044 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156659) := ⟨Elkies28.K28R072.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136044 : Fin 149155) 156659
    Elkies28.K28R072.datum039.translatedRoot Elkies28.K28R072.datum040.translatedRoot Elkies28.K28R072.datum041.translatedRoot
    Elkies28.K28R072.datum039.exponent Elkies28.K28R072.datum040.exponent Elkies28.K28R072.datum041.exponent
    Elkies28.K28R072.datum039.root Elkies28.K28R072.datum040.root Elkies28.K28R072.datum041.root
    14456 14457 14458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum039 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum039 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum039 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum040 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum040 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum040 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum041 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum041 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum041 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136044) =
      [(14456, 2), (14457, 2), (14458, 2)])

/-- Fully split scalar CSR row 136045, above 156703. -/
theorem row_136045 : ordinaryPi (FullData.A.row (136045 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 156703) := ⟨Elkies28.K28R072.datum045.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (136045 : Fin 149155) 156703
    Elkies28.K28R072.datum045.translatedRoot Elkies28.K28R072.datum046.translatedRoot Elkies28.K28R072.datum047.translatedRoot
    Elkies28.K28R072.datum045.exponent Elkies28.K28R072.datum046.exponent Elkies28.K28R072.datum047.exponent
    Elkies28.K28R072.datum045.root Elkies28.K28R072.datum046.root Elkies28.K28R072.datum047.root
    14462 14463 14464
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum045 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum045 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum045 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14462, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum046 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum046 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum046 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum046 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum046 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14463, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum047 ∈ Elkies28.K28C072.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum047 ∈ Elkies28.K28T00N009.rawData := by
        rw [Elkies28.K28T00N009.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum047 ∈ Elkies28.K28T01N001.rawData := by
        rw [Elkies28.K28T01N001.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨14464, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 136045) =
      [(14462, 2), (14463, 2), (14464, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
