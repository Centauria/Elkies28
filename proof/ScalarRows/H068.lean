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
/-- Fully split scalar CSR row 140446, above 489869. -/
theorem row_140446 : ordinaryPi (FullData.A.row (140446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 489869) := ⟨Elkies28.K28Q058.datum052.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140446 : Fin 149155) 489869
    Elkies28.K28Q058.datum052.translatedRoot Elkies28.K28Q058.datum053.translatedRoot Elkies28.K28Q058.datum054.translatedRoot
    Elkies28.K28Q058.datum052.exponent Elkies28.K28Q058.datum053.exponent Elkies28.K28Q058.datum054.exponent
    Elkies28.K28Q058.datum052.root Elkies28.K28Q058.datum053.root Elkies28.K28Q058.datum054.root
    40669 40670 40671
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum052 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum052 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum052 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40669, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum053 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum053 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40670, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum054 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum054 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum054 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40671, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140446) =
      [(40669, 2), (40670, 2), (40671, 2)])

/-- Fully split scalar CSR row 140447, above 489887. -/
theorem row_140447 : ordinaryPi (FullData.A.row (140447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 489887) := ⟨Elkies28.K28Q058.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140447 : Fin 149155) 489887
    Elkies28.K28Q058.datum056.translatedRoot Elkies28.K28Q058.datum057.translatedRoot Elkies28.K28Q058.datum058.translatedRoot
    Elkies28.K28Q058.datum056.exponent Elkies28.K28Q058.datum057.exponent Elkies28.K28Q058.datum058.exponent
    Elkies28.K28Q058.datum056.root Elkies28.K28Q058.datum057.root Elkies28.K28Q058.datum058.root
    40673 40674 40675
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum056 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum056 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum056 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40673, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum057 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum057 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum057 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40674, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum058 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum058 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum058 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40675, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140447) =
      [(40673, 2), (40674, 2), (40675, 2)])

/-- Fully split scalar CSR row 140448, above 490003. -/
theorem row_140448 : ordinaryPi (FullData.A.row (140448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490003) := ⟨Elkies28.K28Q058.datum066.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140448 : Fin 149155) 490003
    Elkies28.K28Q058.datum066.translatedRoot Elkies28.K28Q058.datum067.translatedRoot Elkies28.K28Q058.datum068.translatedRoot
    Elkies28.K28Q058.datum066.exponent Elkies28.K28Q058.datum067.exponent Elkies28.K28Q058.datum068.exponent
    Elkies28.K28Q058.datum066.root Elkies28.K28Q058.datum067.root Elkies28.K28Q058.datum068.root
    40683 40684 40685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum066 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum066 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum066 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum066 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum066 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum067 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum067 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum068 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum068 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140448) =
      [(40683, 2), (40684, 2), (40685, 2)])

/-- Fully split scalar CSR row 140449, above 490249. -/
theorem row_140449 : ordinaryPi (FullData.A.row (140449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490249) := ⟨Elkies28.K28Q058.datum081.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140449 : Fin 149155) 490249
    Elkies28.K28Q058.datum081.translatedRoot Elkies28.K28Q058.datum082.translatedRoot Elkies28.K28Q058.datum083.translatedRoot
    Elkies28.K28Q058.datum081.exponent Elkies28.K28Q058.datum082.exponent Elkies28.K28Q058.datum083.exponent
    Elkies28.K28Q058.datum081.root Elkies28.K28Q058.datum082.root Elkies28.K28Q058.datum083.root
    40698 40699 40700
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum081 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum081 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40698, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum082 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum082 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40699, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum083 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum083 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40700, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140449) =
      [(40698, 2), (40699, 2), (40700, 2)])

/-- Fully split scalar CSR row 140450, above 490283. -/
theorem row_140450 : ordinaryPi (FullData.A.row (140450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490283) := ⟨Elkies28.K28Q058.datum087.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140450 : Fin 149155) 490283
    Elkies28.K28Q058.datum087.translatedRoot Elkies28.K28Q058.datum088.translatedRoot Elkies28.K28Q058.datum089.translatedRoot
    Elkies28.K28Q058.datum087.exponent Elkies28.K28Q058.datum088.exponent Elkies28.K28Q058.datum089.exponent
    Elkies28.K28Q058.datum087.root Elkies28.K28Q058.datum088.root Elkies28.K28Q058.datum089.root
    40704 40705 40706
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum087 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum087 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum087 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40704, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum088 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum088 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum088 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40705, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum089 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum089 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum089 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40706, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140450) =
      [(40704, 2), (40705, 2), (40706, 2)])

/-- Fully split scalar CSR row 140451, above 490493. -/
theorem row_140451 : ordinaryPi (FullData.A.row (140451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490493) := ⟨Elkies28.K28Q058.datum095.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140451 : Fin 149155) 490493
    Elkies28.K28Q058.datum095.translatedRoot Elkies28.K28Q058.datum096.translatedRoot Elkies28.K28Q058.datum097.translatedRoot
    Elkies28.K28Q058.datum095.exponent Elkies28.K28Q058.datum096.exponent Elkies28.K28Q058.datum097.exponent
    Elkies28.K28Q058.datum095.root Elkies28.K28Q058.datum096.root Elkies28.K28Q058.datum097.root
    40712 40713 40714
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum095 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum095 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum095 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum096 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum096 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40713, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum097 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum097 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40714, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140451) =
      [(40712, 2), (40713, 2), (40714, 2)])

/-- Fully split scalar CSR row 140452, above 490661. -/
theorem row_140452 : ordinaryPi (FullData.A.row (140452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490661) := ⟨Elkies28.K28Q058.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140452 : Fin 149155) 490661
    Elkies28.K28Q058.datum106.translatedRoot Elkies28.K28Q058.datum107.translatedRoot Elkies28.K28Q058.datum108.translatedRoot
    Elkies28.K28Q058.datum106.exponent Elkies28.K28Q058.datum107.exponent Elkies28.K28Q058.datum108.exponent
    Elkies28.K28Q058.datum106.root Elkies28.K28Q058.datum107.root Elkies28.K28Q058.datum108.root
    40723 40724 40725
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum106 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum106 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum107 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum107 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40724, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum108 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum108 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40725, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140452) =
      [(40723, 2), (40724, 2), (40725, 2)])

/-- Fully split scalar CSR row 140453, above 490697. -/
theorem row_140453 : ordinaryPi (FullData.A.row (140453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490697) := ⟨Elkies28.K28Q058.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140453 : Fin 149155) 490697
    Elkies28.K28Q058.datum110.translatedRoot Elkies28.K28Q058.datum111.translatedRoot Elkies28.K28Q058.datum112.translatedRoot
    Elkies28.K28Q058.datum110.exponent Elkies28.K28Q058.datum111.exponent Elkies28.K28Q058.datum112.exponent
    Elkies28.K28Q058.datum110.root Elkies28.K28Q058.datum111.root Elkies28.K28Q058.datum112.root
    40727 40728 40729
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum110 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum110 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40727, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum111 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum111 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum112 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum112 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40729, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140453) =
      [(40727, 2), (40728, 2), (40729, 2)])

/-- Fully split scalar CSR row 140454, above 490769. -/
theorem row_140454 : ordinaryPi (FullData.A.row (140454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490769) := ⟨Elkies28.K28Q058.datum114.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140454 : Fin 149155) 490769
    Elkies28.K28Q058.datum114.translatedRoot Elkies28.K28Q058.datum115.translatedRoot Elkies28.K28Q058.datum116.translatedRoot
    Elkies28.K28Q058.datum114.exponent Elkies28.K28Q058.datum115.exponent Elkies28.K28Q058.datum116.exponent
    Elkies28.K28Q058.datum114.root Elkies28.K28Q058.datum115.root Elkies28.K28Q058.datum116.root
    40731 40732 40733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum114 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum114 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum115 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum115 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum116 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum116 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140454) =
      [(40731, 2), (40732, 2), (40733, 2)])

/-- Fully split scalar CSR row 140455, above 490829. -/
theorem row_140455 : ordinaryPi (FullData.A.row (140455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490829) := ⟨Elkies28.K28Q058.datum118.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140455 : Fin 149155) 490829
    Elkies28.K28Q058.datum118.translatedRoot Elkies28.K28Q058.datum119.translatedRoot Elkies28.K28Q058.datum120.translatedRoot
    Elkies28.K28Q058.datum118.exponent Elkies28.K28Q058.datum119.exponent Elkies28.K28Q058.datum120.exponent
    Elkies28.K28Q058.datum118.root Elkies28.K28Q058.datum119.root Elkies28.K28Q058.datum120.root
    40735 40736 40737
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum118 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum118 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40735, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum119 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum119 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum119 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40736, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum120 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum120 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum120 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40737, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140455) =
      [(40735, 2), (40736, 2), (40737, 2)])

/-- Fully split scalar CSR row 140456, above 490913. -/
theorem row_140456 : ordinaryPi (FullData.A.row (140456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490913) := ⟨Elkies28.K28Q058.datum124.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140456 : Fin 149155) 490913
    Elkies28.K28Q058.datum124.translatedRoot Elkies28.K28Q058.datum125.translatedRoot Elkies28.K28Q058.datum126.translatedRoot
    Elkies28.K28Q058.datum124.exponent Elkies28.K28Q058.datum125.exponent Elkies28.K28Q058.datum126.exponent
    Elkies28.K28Q058.datum124.root Elkies28.K28Q058.datum125.root Elkies28.K28Q058.datum126.root
    40741 40742 40743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum124 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum124 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum125 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum125 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum126 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum126 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140456) =
      [(40741, 2), (40742, 2), (40743, 2)])

/-- Fully split scalar CSR row 140457, above 490921. -/
theorem row_140457 : ordinaryPi (FullData.A.row (140457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490921) := ⟨Elkies28.K28Q058.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140457 : Fin 149155) 490921
    Elkies28.K28Q058.datum127.translatedRoot Elkies28.K28Q058.datum128.translatedRoot Elkies28.K28Q058.datum129.translatedRoot
    Elkies28.K28Q058.datum127.exponent Elkies28.K28Q058.datum128.exponent Elkies28.K28Q058.datum129.exponent
    Elkies28.K28Q058.datum127.root Elkies28.K28Q058.datum128.root Elkies28.K28Q058.datum129.root
    40744 40745 40746
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum127 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum127 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40744, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum128 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum128 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40745, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum129 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum129 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40746, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140457) =
      [(40744, 2), (40745, 2), (40746, 2)])

/-- Fully split scalar CSR row 140458, above 490949. -/
theorem row_140458 : ordinaryPi (FullData.A.row (140458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490949) := ⟨Elkies28.K28Q058.datum131.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140458 : Fin 149155) 490949
    Elkies28.K28Q058.datum131.translatedRoot Elkies28.K28Q058.datum132.translatedRoot Elkies28.K28Q058.datum133.translatedRoot
    Elkies28.K28Q058.datum131.exponent Elkies28.K28Q058.datum132.exponent Elkies28.K28Q058.datum133.exponent
    Elkies28.K28Q058.datum131.root Elkies28.K28Q058.datum132.root Elkies28.K28Q058.datum133.root
    40748 40749 40750
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum131 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum131 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum132 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum132 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum132 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40749, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum133 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum133 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum133 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum133 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum133 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40750, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140458) =
      [(40748, 2), (40749, 2), (40750, 2)])

/-- Fully split scalar CSR row 140459, above 490967. -/
theorem row_140459 : ordinaryPi (FullData.A.row (140459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 490967) := ⟨Elkies28.K28Q058.datum136.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140459 : Fin 149155) 490967
    Elkies28.K28Q058.datum136.translatedRoot Elkies28.K28Q058.datum137.translatedRoot Elkies28.K28Q058.datum138.translatedRoot
    Elkies28.K28Q058.datum136.exponent Elkies28.K28Q058.datum137.exponent Elkies28.K28Q058.datum138.exponent
    Elkies28.K28Q058.datum136.root Elkies28.K28Q058.datum137.root Elkies28.K28Q058.datum138.root
    40753 40754 40755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum136 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum136 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum137 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum137 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum137 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum138 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum138 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum138 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140459) =
      [(40753, 2), (40754, 2), (40755, 2)])

/-- Fully split scalar CSR row 140460, above 491039. -/
theorem row_140460 : ordinaryPi (FullData.A.row (140460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491039) := ⟨Elkies28.K28Q058.datum140.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140460 : Fin 149155) 491039
    Elkies28.K28Q058.datum140.translatedRoot Elkies28.K28Q058.datum141.translatedRoot Elkies28.K28Q058.datum142.translatedRoot
    Elkies28.K28Q058.datum140.exponent Elkies28.K28Q058.datum141.exponent Elkies28.K28Q058.datum142.exponent
    Elkies28.K28Q058.datum140.root Elkies28.K28Q058.datum141.root Elkies28.K28Q058.datum142.root
    40757 40758 40759
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum140 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum140 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum140 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40757, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum141 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum141 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40758, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum142 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum142 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40759, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140460) =
      [(40757, 2), (40758, 2), (40759, 2)])

/-- Fully split scalar CSR row 140461, above 491083. -/
theorem row_140461 : ordinaryPi (FullData.A.row (140461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491083) := ⟨Elkies28.K28Q058.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140461 : Fin 149155) 491083
    Elkies28.K28Q058.datum145.translatedRoot Elkies28.K28Q058.datum146.translatedRoot Elkies28.K28Q058.datum147.translatedRoot
    Elkies28.K28Q058.datum145.exponent Elkies28.K28Q058.datum146.exponent Elkies28.K28Q058.datum147.exponent
    Elkies28.K28Q058.datum145.root Elkies28.K28Q058.datum146.root Elkies28.K28Q058.datum147.root
    40762 40763 40764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum145 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum145 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum145 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum146 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum146 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum146 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum147 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum147 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum147 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140461) =
      [(40762, 2), (40763, 2), (40764, 2)])

/-- Fully split scalar CSR row 140462, above 491129. -/
theorem row_140462 : ordinaryPi (FullData.A.row (140462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491129) := ⟨Elkies28.K28Q058.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140462 : Fin 149155) 491129
    Elkies28.K28Q058.datum148.translatedRoot Elkies28.K28Q058.datum149.translatedRoot Elkies28.K28Q058.datum150.translatedRoot
    Elkies28.K28Q058.datum148.exponent Elkies28.K28Q058.datum149.exponent Elkies28.K28Q058.datum150.exponent
    Elkies28.K28Q058.datum148.root Elkies28.K28Q058.datum149.root Elkies28.K28Q058.datum150.root
    40765 40766 40767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum148 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum148 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum149 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum149 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum150 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum150 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140462) =
      [(40765, 2), (40766, 2), (40767, 2)])

/-- Fully split scalar CSR row 140463, above 491279. -/
theorem row_140463 : ordinaryPi (FullData.A.row (140463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491279) := ⟨Elkies28.K28Q058.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140463 : Fin 149155) 491279
    Elkies28.K28Q058.datum155.translatedRoot Elkies28.K28Q058.datum156.translatedRoot Elkies28.K28Q058.datum157.translatedRoot
    Elkies28.K28Q058.datum155.exponent Elkies28.K28Q058.datum156.exponent Elkies28.K28Q058.datum157.exponent
    Elkies28.K28Q058.datum155.root Elkies28.K28Q058.datum156.root Elkies28.K28Q058.datum157.root
    40772 40773 40774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum155 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum155 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum156 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum156 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum157 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum157 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140463) =
      [(40772, 2), (40773, 2), (40774, 2)])

/-- Fully split scalar CSR row 140464, above 491357. -/
theorem row_140464 : ordinaryPi (FullData.A.row (140464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491357) := ⟨Elkies28.K28Q058.datum161.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140464 : Fin 149155) 491357
    Elkies28.K28Q058.datum161.translatedRoot Elkies28.K28Q058.datum162.translatedRoot Elkies28.K28Q058.datum163.translatedRoot
    Elkies28.K28Q058.datum161.exponent Elkies28.K28Q058.datum162.exponent Elkies28.K28Q058.datum163.exponent
    Elkies28.K28Q058.datum161.root Elkies28.K28Q058.datum162.root Elkies28.K28Q058.datum163.root
    40778 40779 40780
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum161 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum161 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum162 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum162 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40779, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum163 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum163 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum163 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40780, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140464) =
      [(40778, 2), (40779, 2), (40780, 2)])

/-- Fully split scalar CSR row 140465, above 491377. -/
theorem row_140465 : ordinaryPi (FullData.A.row (140465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491377) := ⟨Elkies28.K28Q058.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140465 : Fin 149155) 491377
    Elkies28.K28Q058.datum165.translatedRoot Elkies28.K28Q058.datum166.translatedRoot Elkies28.K28Q058.datum167.translatedRoot
    Elkies28.K28Q058.datum165.exponent Elkies28.K28Q058.datum166.exponent Elkies28.K28Q058.datum167.exponent
    Elkies28.K28Q058.datum165.root Elkies28.K28Q058.datum166.root Elkies28.K28Q058.datum167.root
    40782 40783 40784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum165 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum165 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum165 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum166 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum166 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum166 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum167 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum167 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum167 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140465) =
      [(40782, 2), (40783, 2), (40784, 2)])

/-- Fully split scalar CSR row 140466, above 491423. -/
theorem row_140466 : ordinaryPi (FullData.A.row (140466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491423) := ⟨Elkies28.K28Q058.datum168.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140466 : Fin 149155) 491423
    Elkies28.K28Q058.datum168.translatedRoot Elkies28.K28Q058.datum169.translatedRoot Elkies28.K28Q058.datum170.translatedRoot
    Elkies28.K28Q058.datum168.exponent Elkies28.K28Q058.datum169.exponent Elkies28.K28Q058.datum170.exponent
    Elkies28.K28Q058.datum168.root Elkies28.K28Q058.datum169.root Elkies28.K28Q058.datum170.root
    40785 40786 40787
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum168 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum168 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum168 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40785, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum169 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum169 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum169 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum169 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum169 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40786, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum170 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum170 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum170 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40787, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140466) =
      [(40785, 2), (40786, 2), (40787, 2)])

/-- Fully split scalar CSR row 140467, above 491483. -/
theorem row_140467 : ordinaryPi (FullData.A.row (140467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491483) := ⟨Elkies28.K28Q058.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140467 : Fin 149155) 491483
    Elkies28.K28Q058.datum172.translatedRoot Elkies28.K28Q058.datum173.translatedRoot Elkies28.K28Q058.datum174.translatedRoot
    Elkies28.K28Q058.datum172.exponent Elkies28.K28Q058.datum173.exponent Elkies28.K28Q058.datum174.exponent
    Elkies28.K28Q058.datum172.root Elkies28.K28Q058.datum173.root Elkies28.K28Q058.datum174.root
    40789 40790 40791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum172 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum172 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum172 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum173 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum173 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum173 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum174 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum174 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum174 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140467) =
      [(40789, 2), (40790, 2), (40791, 2)])

/-- Fully split scalar CSR row 140468, above 491489. -/
theorem row_140468 : ordinaryPi (FullData.A.row (140468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491489) := ⟨Elkies28.K28Q058.datum175.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140468 : Fin 149155) 491489
    Elkies28.K28Q058.datum175.translatedRoot Elkies28.K28Q058.datum176.translatedRoot Elkies28.K28Q058.datum177.translatedRoot
    Elkies28.K28Q058.datum175.exponent Elkies28.K28Q058.datum176.exponent Elkies28.K28Q058.datum177.exponent
    Elkies28.K28Q058.datum175.root Elkies28.K28Q058.datum176.root Elkies28.K28Q058.datum177.root
    40792 40793 40794
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum175 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum175 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum175 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum176 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum176 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum176 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40793, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum177 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨194, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum177 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum177 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum177 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum177 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40794, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140468) =
      [(40792, 2), (40793, 2), (40794, 2)])

/-- Fully split scalar CSR row 140469, above 491501. -/
theorem row_140469 : ordinaryPi (FullData.A.row (140469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491501) := ⟨Elkies28.K28Q058.datum179.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140469 : Fin 149155) 491501
    Elkies28.K28Q058.datum179.translatedRoot Elkies28.K28Q058.datum180.translatedRoot Elkies28.K28Q058.datum181.translatedRoot
    Elkies28.K28Q058.datum179.exponent Elkies28.K28Q058.datum180.exponent Elkies28.K28Q058.datum181.exponent
    Elkies28.K28Q058.datum179.root Elkies28.K28Q058.datum180.root Elkies28.K28Q058.datum181.root
    40796 40797 40798
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum179 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum179 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum180 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum180 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40797, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum181 ∈ Elkies28.K28C203.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum181 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc)))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum181 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40798, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140469) =
      [(40796, 2), (40797, 2), (40798, 2)])

/-- Fully split scalar CSR row 140470, above 491633. -/
theorem row_140470 : ordinaryPi (FullData.A.row (140470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491633) := ⟨Elkies28.K28Q058.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140470 : Fin 149155) 491633
    Elkies28.K28Q058.datum191.translatedRoot Elkies28.K28Q058.datum192.translatedRoot Elkies28.K28Q058.datum193.translatedRoot
    Elkies28.K28Q058.datum191.exponent Elkies28.K28Q058.datum192.exponent Elkies28.K28Q058.datum193.exponent
    Elkies28.K28Q058.datum191.root Elkies28.K28Q058.datum192.root Elkies28.K28Q058.datum193.root
    40808 40809 40810
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum191 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum191 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum192 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum192 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40809, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum193 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum193 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40810, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140470) =
      [(40808, 2), (40809, 2), (40810, 2)])

/-- Fully split scalar CSR row 140471, above 491707. -/
theorem row_140471 : ordinaryPi (FullData.A.row (140471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491707) := ⟨Elkies28.K28Q058.datum195.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140471 : Fin 149155) 491707
    Elkies28.K28Q058.datum195.translatedRoot Elkies28.K28Q058.datum196.translatedRoot Elkies28.K28Q058.datum197.translatedRoot
    Elkies28.K28Q058.datum195.exponent Elkies28.K28Q058.datum196.exponent Elkies28.K28Q058.datum197.exponent
    Elkies28.K28Q058.datum195.root Elkies28.K28Q058.datum196.root Elkies28.K28Q058.datum197.root
    40812 40813 40814
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum195 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum195 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40812, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum196 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum196 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum196 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum196 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum196 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40813, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum197 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum197 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum197 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40814, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140471) =
      [(40812, 2), (40813, 2), (40814, 2)])

/-- Fully split scalar CSR row 140472, above 491797. -/
theorem row_140472 : ordinaryPi (FullData.A.row (140472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491797) := ⟨Elkies28.K28Q058.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140472 : Fin 149155) 491797
    Elkies28.K28Q058.datum201.translatedRoot Elkies28.K28Q058.datum202.translatedRoot Elkies28.K28Q058.datum203.translatedRoot
    Elkies28.K28Q058.datum201.exponent Elkies28.K28Q058.datum202.exponent Elkies28.K28Q058.datum203.exponent
    Elkies28.K28Q058.datum201.root Elkies28.K28Q058.datum202.root Elkies28.K28Q058.datum203.root
    40818 40819 40820
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum201 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum201 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40818, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum202 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum202 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum203 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum203 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40820, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140472) =
      [(40818, 2), (40819, 2), (40820, 2)])

/-- Fully split scalar CSR row 140473, above 491837. -/
theorem row_140473 : ordinaryPi (FullData.A.row (140473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491837) := ⟨Elkies28.K28Q058.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140473 : Fin 149155) 491837
    Elkies28.K28Q058.datum206.translatedRoot Elkies28.K28Q058.datum207.translatedRoot Elkies28.K28Q058.datum208.translatedRoot
    Elkies28.K28Q058.datum206.exponent Elkies28.K28Q058.datum207.exponent Elkies28.K28Q058.datum208.exponent
    Elkies28.K28Q058.datum206.root Elkies28.K28Q058.datum207.root Elkies28.K28Q058.datum208.root
    40823 40824 40825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum206 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum206 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum207 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum207 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum207 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum208 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum208 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140473) =
      [(40823, 2), (40824, 2), (40825, 2)])

/-- Fully split scalar CSR row 140474, above 491923. -/
theorem row_140474 : ordinaryPi (FullData.A.row (140474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 491923) := ⟨Elkies28.K28Q058.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140474 : Fin 149155) 491923
    Elkies28.K28Q058.datum211.translatedRoot Elkies28.K28Q058.datum212.translatedRoot Elkies28.K28Q058.datum213.translatedRoot
    Elkies28.K28Q058.datum211.exponent Elkies28.K28Q058.datum212.exponent Elkies28.K28Q058.datum213.exponent
    Elkies28.K28Q058.datum211.root Elkies28.K28Q058.datum212.root Elkies28.K28Q058.datum213.root
    40828 40829 40830
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum211 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum211 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum212 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum212 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40829, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum213 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum213 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40830, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140474) =
      [(40828, 2), (40829, 2), (40830, 2)])

/-- Fully split scalar CSR row 140475, above 492113. -/
theorem row_140475 : ordinaryPi (FullData.A.row (140475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 492113) := ⟨Elkies28.K28Q058.datum223.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140475 : Fin 149155) 492113
    Elkies28.K28Q058.datum223.translatedRoot Elkies28.K28Q058.datum224.translatedRoot Elkies28.K28Q058.datum225.translatedRoot
    Elkies28.K28Q058.datum223.exponent Elkies28.K28Q058.datum224.exponent Elkies28.K28Q058.datum225.exponent
    Elkies28.K28Q058.datum223.root Elkies28.K28Q058.datum224.root Elkies28.K28Q058.datum225.root
    40840 40841 40842
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum223 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum223 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum223 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum224 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum224 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40841, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum225 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum225 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40842, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140475) =
      [(40840, 2), (40841, 2), (40842, 2)])

/-- Fully split scalar CSR row 140476, above 492227. -/
theorem row_140476 : ordinaryPi (FullData.A.row (140476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 492227) := ⟨Elkies28.K28Q058.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140476 : Fin 149155) 492227
    Elkies28.K28Q058.datum226.translatedRoot Elkies28.K28Q058.datum227.translatedRoot Elkies28.K28Q058.datum228.translatedRoot
    Elkies28.K28Q058.datum226.exponent Elkies28.K28Q058.datum227.exponent Elkies28.K28Q058.datum228.exponent
    Elkies28.K28Q058.datum226.root Elkies28.K28Q058.datum227.root Elkies28.K28Q058.datum228.root
    40843 40844 40845
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum226 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum226 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum227 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum227 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum227 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40844, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum228 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum228 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40845, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140476) =
      [(40843, 2), (40844, 2), (40845, 2)])

/-- Fully split scalar CSR row 140477, above 492409. -/
theorem row_140477 : ordinaryPi (FullData.A.row (140477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 492409) := ⟨Elkies28.K28Q058.datum236.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140477 : Fin 149155) 492409
    Elkies28.K28Q058.datum236.translatedRoot Elkies28.K28Q058.datum237.translatedRoot Elkies28.K28Q058.datum238.translatedRoot
    Elkies28.K28Q058.datum236.exponent Elkies28.K28Q058.datum237.exponent Elkies28.K28Q058.datum238.exponent
    Elkies28.K28Q058.datum236.root Elkies28.K28Q058.datum237.root Elkies28.K28Q058.datum238.root
    40853 40854 40855
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum236 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum236 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum236 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40853, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum237 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum237 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum237 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40854, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum238 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum238 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum238 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum238 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum238 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40855, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140477) =
      [(40853, 2), (40854, 2), (40855, 2)])

/-- Fully split scalar CSR row 140478, above 492467. -/
theorem row_140478 : ordinaryPi (FullData.A.row (140478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 492467) := ⟨Elkies28.K28Q058.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140478 : Fin 149155) 492467
    Elkies28.K28Q058.datum242.translatedRoot Elkies28.K28Q058.datum243.translatedRoot Elkies28.K28Q058.datum244.translatedRoot
    Elkies28.K28Q058.datum242.exponent Elkies28.K28Q058.datum243.exponent Elkies28.K28Q058.datum244.exponent
    Elkies28.K28Q058.datum242.root Elkies28.K28Q058.datum243.root Elkies28.K28Q058.datum244.root
    40859 40860 40861
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum242 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum242 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum242 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum243 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum243 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum243 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40860, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum244 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum244 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum244 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40861, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140478) =
      [(40859, 2), (40860, 2), (40861, 2)])

/-- Fully split scalar CSR row 140479, above 492619. -/
theorem row_140479 : ordinaryPi (FullData.A.row (140479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 492619) := ⟨Elkies28.K28Q058.datum249.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140479 : Fin 149155) 492619
    Elkies28.K28Q058.datum249.translatedRoot Elkies28.K28Q058.datum250.translatedRoot Elkies28.K28Q058.datum251.translatedRoot
    Elkies28.K28Q058.datum249.exponent Elkies28.K28Q058.datum250.exponent Elkies28.K28Q058.datum251.exponent
    Elkies28.K28Q058.datum249.root Elkies28.K28Q058.datum250.root Elkies28.K28Q058.datum251.root
    40866 40867 40868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum249 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum249 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum249 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum250 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum250 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum250 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum251 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum251 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum251 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140479) =
      [(40866, 2), (40867, 2), (40868, 2)])

/-- Fully split scalar CSR row 140480, above 492671. -/
theorem row_140480 : ordinaryPi (FullData.A.row (140480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 492671) := ⟨Elkies28.K28Q058.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140480 : Fin 149155) 492671
    Elkies28.K28Q058.datum254.translatedRoot Elkies28.K28Q058.datum255.translatedRoot Elkies28.K28Q058.datum256.translatedRoot
    Elkies28.K28Q058.datum254.exponent Elkies28.K28Q058.datum255.exponent Elkies28.K28Q058.datum256.exponent
    Elkies28.K28Q058.datum254.root Elkies28.K28Q058.datum255.root Elkies28.K28Q058.datum256.root
    40871 40872 40873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum254 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum254 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum254 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum255 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum255 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum255 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum256 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum256 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum256 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140480) =
      [(40871, 2), (40872, 2), (40873, 2)])

/-- Fully split scalar CSR row 140481, above 492911. -/
theorem row_140481 : ordinaryPi (FullData.A.row (140481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 492911) := ⟨Elkies28.K28Q058.datum268.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140481 : Fin 149155) 492911
    Elkies28.K28Q058.datum268.translatedRoot Elkies28.K28Q058.datum269.translatedRoot Elkies28.K28Q058.datum270.translatedRoot
    Elkies28.K28Q058.datum268.exponent Elkies28.K28Q058.datum269.exponent Elkies28.K28Q058.datum270.exponent
    Elkies28.K28Q058.datum268.root Elkies28.K28Q058.datum269.root Elkies28.K28Q058.datum270.root
    40885 40886 40887
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum268 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum268 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum268 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40885, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum269 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum269 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum269 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum269 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum269 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40886, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum270 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum270 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum270 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum270 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum270 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40887, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140481) =
      [(40885, 2), (40886, 2), (40887, 2)])

/-- Fully split scalar CSR row 140482, above 493027. -/
theorem row_140482 : ordinaryPi (FullData.A.row (140482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493027) := ⟨Elkies28.K28Q058.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140482 : Fin 149155) 493027
    Elkies28.K28Q058.datum273.translatedRoot Elkies28.K28Q058.datum274.translatedRoot Elkies28.K28Q058.datum275.translatedRoot
    Elkies28.K28Q058.datum273.exponent Elkies28.K28Q058.datum274.exponent Elkies28.K28Q058.datum275.exponent
    Elkies28.K28Q058.datum273.root Elkies28.K28Q058.datum274.root Elkies28.K28Q058.datum275.root
    40890 40891 40892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum273 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum273 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum273 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum274 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum274 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum274 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum275 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum275 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum275 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140482) =
      [(40890, 2), (40891, 2), (40892, 2)])

/-- Fully split scalar CSR row 140483, above 493049. -/
theorem row_140483 : ordinaryPi (FullData.A.row (140483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493049) := ⟨Elkies28.K28Q058.datum276.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140483 : Fin 149155) 493049
    Elkies28.K28Q058.datum276.translatedRoot Elkies28.K28Q058.datum277.translatedRoot Elkies28.K28Q058.datum278.translatedRoot
    Elkies28.K28Q058.datum276.exponent Elkies28.K28Q058.datum277.exponent Elkies28.K28Q058.datum278.exponent
    Elkies28.K28Q058.datum276.root Elkies28.K28Q058.datum277.root Elkies28.K28Q058.datum278.root
    40893 40894 40895
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum276 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum276 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum276 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum276 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum276 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40893, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum277 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum277 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum277 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum278 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum278 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum278 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40895, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140483) =
      [(40893, 2), (40894, 2), (40895, 2)])

/-- Fully split scalar CSR row 140484, above 493243. -/
theorem row_140484 : ordinaryPi (FullData.A.row (140484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493243) := ⟨Elkies28.K28Q058.datum293.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140484 : Fin 149155) 493243
    Elkies28.K28Q058.datum293.translatedRoot Elkies28.K28Q058.datum294.translatedRoot Elkies28.K28Q058.datum295.translatedRoot
    Elkies28.K28Q058.datum293.exponent Elkies28.K28Q058.datum294.exponent Elkies28.K28Q058.datum295.exponent
    Elkies28.K28Q058.datum293.root Elkies28.K28Q058.datum294.root Elkies28.K28Q058.datum295.root
    40910 40911 40912
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum293 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum293 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum293 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum294 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum294 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum294 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40911, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum295 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum295 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum295 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40912, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140484) =
      [(40910, 2), (40911, 2), (40912, 2)])

/-- Fully split scalar CSR row 140485, above 493249. -/
theorem row_140485 : ordinaryPi (FullData.A.row (140485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493249) := ⟨Elkies28.K28Q058.datum296.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140485 : Fin 149155) 493249
    Elkies28.K28Q058.datum296.translatedRoot Elkies28.K28Q058.datum297.translatedRoot Elkies28.K28Q058.datum298.translatedRoot
    Elkies28.K28Q058.datum296.exponent Elkies28.K28Q058.datum297.exponent Elkies28.K28Q058.datum298.exponent
    Elkies28.K28Q058.datum296.root Elkies28.K28Q058.datum297.root Elkies28.K28Q058.datum298.root
    40913 40914 40915
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum296 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum296 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum296 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40913, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum297 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum297 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum297 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40914, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum298 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum298 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum298 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40915, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140485) =
      [(40913, 2), (40914, 2), (40915, 2)])

/-- Fully split scalar CSR row 140486, above 493333. -/
theorem row_140486 : ordinaryPi (FullData.A.row (140486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493333) := ⟨Elkies28.K28Q058.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140486 : Fin 149155) 493333
    Elkies28.K28Q058.datum301.translatedRoot Elkies28.K28Q058.datum302.translatedRoot Elkies28.K28Q058.datum303.translatedRoot
    Elkies28.K28Q058.datum301.exponent Elkies28.K28Q058.datum302.exponent Elkies28.K28Q058.datum303.exponent
    Elkies28.K28Q058.datum301.root Elkies28.K28Q058.datum302.root Elkies28.K28Q058.datum303.root
    40918 40919 40920
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum301 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum301 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum301 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40918, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum302 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum302 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum302 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40919, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum303 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum303 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum303 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40920, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140486) =
      [(40918, 2), (40919, 2), (40920, 2)])

/-- Fully split scalar CSR row 140487, above 493351. -/
theorem row_140487 : ordinaryPi (FullData.A.row (140487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493351) := ⟨Elkies28.K28Q058.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140487 : Fin 149155) 493351
    Elkies28.K28Q058.datum304.translatedRoot Elkies28.K28Q058.datum305.translatedRoot Elkies28.K28Q058.datum306.translatedRoot
    Elkies28.K28Q058.datum304.exponent Elkies28.K28Q058.datum305.exponent Elkies28.K28Q058.datum306.exponent
    Elkies28.K28Q058.datum304.root Elkies28.K28Q058.datum305.root Elkies28.K28Q058.datum306.root
    40921 40922 40923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum304 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum304 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum304 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum305 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum305 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum305 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum306 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum306 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum306 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140487) =
      [(40921, 2), (40922, 2), (40923, 2)])

/-- Fully split scalar CSR row 140488, above 493403. -/
theorem row_140488 : ordinaryPi (FullData.A.row (140488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493403) := ⟨Elkies28.K28Q058.datum309.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140488 : Fin 149155) 493403
    Elkies28.K28Q058.datum309.translatedRoot Elkies28.K28Q058.datum310.translatedRoot Elkies28.K28Q058.datum311.translatedRoot
    Elkies28.K28Q058.datum309.exponent Elkies28.K28Q058.datum310.exponent Elkies28.K28Q058.datum311.exponent
    Elkies28.K28Q058.datum309.root Elkies28.K28Q058.datum310.root Elkies28.K28Q058.datum311.root
    40926 40927 40928
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum309 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum309 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum309 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40926, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum310 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum310 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum310 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40927, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum311 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum311 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum311 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40928, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140488) =
      [(40926, 2), (40927, 2), (40928, 2)])

/-- Fully split scalar CSR row 140489, above 493583. -/
theorem row_140489 : ordinaryPi (FullData.A.row (140489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493583) := ⟨Elkies28.K28Q058.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140489 : Fin 149155) 493583
    Elkies28.K28Q058.datum320.translatedRoot Elkies28.K28Q058.datum321.translatedRoot Elkies28.K28Q058.datum322.translatedRoot
    Elkies28.K28Q058.datum320.exponent Elkies28.K28Q058.datum321.exponent Elkies28.K28Q058.datum322.exponent
    Elkies28.K28Q058.datum320.root Elkies28.K28Q058.datum321.root Elkies28.K28Q058.datum322.root
    40937 40938 40939
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum320 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum320 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum320 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40937, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum321 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum321 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum321 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40938, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum322 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum322 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum322 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40939, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140489) =
      [(40937, 2), (40938, 2), (40939, 2)])

/-- Fully split scalar CSR row 140490, above 493709. -/
theorem row_140490 : ordinaryPi (FullData.A.row (140490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493709) := ⟨Elkies28.K28Q058.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140490 : Fin 149155) 493709
    Elkies28.K28Q058.datum326.translatedRoot Elkies28.K28Q058.datum327.translatedRoot Elkies28.K28Q058.datum328.translatedRoot
    Elkies28.K28Q058.datum326.exponent Elkies28.K28Q058.datum327.exponent Elkies28.K28Q058.datum328.exponent
    Elkies28.K28Q058.datum326.root Elkies28.K28Q058.datum327.root Elkies28.K28Q058.datum328.root
    40943 40944 40945
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum326 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum326 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum326 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40943, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum327 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum327 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum327 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40944, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum328 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum328 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum328 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40945, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140490) =
      [(40943, 2), (40944, 2), (40945, 2)])

/-- Fully split scalar CSR row 140491, above 493733. -/
theorem row_140491 : ordinaryPi (FullData.A.row (140491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493733) := ⟨Elkies28.K28Q058.datum332.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140491 : Fin 149155) 493733
    Elkies28.K28Q058.datum332.translatedRoot Elkies28.K28Q058.datum333.translatedRoot Elkies28.K28Q058.datum334.translatedRoot
    Elkies28.K28Q058.datum332.exponent Elkies28.K28Q058.datum333.exponent Elkies28.K28Q058.datum334.exponent
    Elkies28.K28Q058.datum332.root Elkies28.K28Q058.datum333.root Elkies28.K28Q058.datum334.root
    40949 40950 40951
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum332 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum332 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum332 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum333 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum333 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum333 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40950, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum334 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum334 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum334 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40951, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140491) =
      [(40949, 2), (40950, 2), (40951, 2)])

/-- Fully split scalar CSR row 140492, above 493853. -/
theorem row_140492 : ordinaryPi (FullData.A.row (140492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493853) := ⟨Elkies28.K28Q058.datum340.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140492 : Fin 149155) 493853
    Elkies28.K28Q058.datum340.translatedRoot Elkies28.K28Q058.datum341.translatedRoot Elkies28.K28Q058.datum342.translatedRoot
    Elkies28.K28Q058.datum340.exponent Elkies28.K28Q058.datum341.exponent Elkies28.K28Q058.datum342.exponent
    Elkies28.K28Q058.datum340.root Elkies28.K28Q058.datum341.root Elkies28.K28Q058.datum342.root
    40957 40958 40959
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum340 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum340 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum340 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40957, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum341 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum341 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum341 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum341 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum341 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40958, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum342 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum342 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum342 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40959, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140492) =
      [(40957, 2), (40958, 2), (40959, 2)])

/-- Fully split scalar CSR row 140493, above 493877. -/
theorem row_140493 : ordinaryPi (FullData.A.row (140493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 493877) := ⟨Elkies28.K28Q058.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140493 : Fin 149155) 493877
    Elkies28.K28Q058.datum344.translatedRoot Elkies28.K28Q058.datum345.translatedRoot Elkies28.K28Q058.datum346.translatedRoot
    Elkies28.K28Q058.datum344.exponent Elkies28.K28Q058.datum345.exponent Elkies28.K28Q058.datum346.exponent
    Elkies28.K28Q058.datum344.root Elkies28.K28Q058.datum345.root Elkies28.K28Q058.datum346.root
    40961 40962 40963
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum344 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum344 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum344 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40961, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum345 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum345 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum345 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40962, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum346 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum346 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum346 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40963, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140493) =
      [(40961, 2), (40962, 2), (40963, 2)])

/-- Fully split scalar CSR row 140494, above 494023. -/
theorem row_140494 : ordinaryPi (FullData.A.row (140494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494023) := ⟨Elkies28.K28Q058.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140494 : Fin 149155) 494023
    Elkies28.K28Q058.datum355.translatedRoot Elkies28.K28Q058.datum356.translatedRoot Elkies28.K28Q058.datum357.translatedRoot
    Elkies28.K28Q058.datum355.exponent Elkies28.K28Q058.datum356.exponent Elkies28.K28Q058.datum357.exponent
    Elkies28.K28Q058.datum355.root Elkies28.K28Q058.datum356.root Elkies28.K28Q058.datum357.root
    40972 40973 40974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum355 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum355 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum355 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum356 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum356 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum356 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum357 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum357 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum357 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140494) =
      [(40972, 2), (40973, 2), (40974, 2)])

/-- Fully split scalar CSR row 140495, above 494107. -/
theorem row_140495 : ordinaryPi (FullData.A.row (140495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494107) := ⟨Elkies28.K28Q058.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140495 : Fin 149155) 494107
    Elkies28.K28Q058.datum361.translatedRoot Elkies28.K28Q058.datum362.translatedRoot Elkies28.K28Q058.datum363.translatedRoot
    Elkies28.K28Q058.datum361.exponent Elkies28.K28Q058.datum362.exponent Elkies28.K28Q058.datum363.exponent
    Elkies28.K28Q058.datum361.root Elkies28.K28Q058.datum362.root Elkies28.K28Q058.datum363.root
    40978 40979 40980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum361 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum361 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum361 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum362 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum362 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum362 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum363 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum363 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum363 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140495) =
      [(40978, 2), (40979, 2), (40980, 2)])

/-- Fully split scalar CSR row 140496, above 494267. -/
theorem row_140496 : ordinaryPi (FullData.A.row (140496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494267) := ⟨Elkies28.K28Q058.datum369.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140496 : Fin 149155) 494267
    Elkies28.K28Q058.datum369.translatedRoot Elkies28.K28Q058.datum370.translatedRoot Elkies28.K28Q058.datum371.translatedRoot
    Elkies28.K28Q058.datum369.exponent Elkies28.K28Q058.datum370.exponent Elkies28.K28Q058.datum371.exponent
    Elkies28.K28Q058.datum369.root Elkies28.K28Q058.datum370.root Elkies28.K28Q058.datum371.root
    40986 40987 40988
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum369 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨186, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum369 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum369 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum369 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum369 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40986, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum370 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum370 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum370 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum371 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum371 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum371 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40988, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140496) =
      [(40986, 2), (40987, 2), (40988, 2)])

/-- Fully split scalar CSR row 140497, above 494281. -/
theorem row_140497 : ordinaryPi (FullData.A.row (140497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494281) := ⟨Elkies28.K28Q058.datum373.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140497 : Fin 149155) 494281
    Elkies28.K28Q058.datum373.translatedRoot Elkies28.K28Q058.datum374.translatedRoot Elkies28.K28Q058.datum375.translatedRoot
    Elkies28.K28Q058.datum373.exponent Elkies28.K28Q058.datum374.exponent Elkies28.K28Q058.datum375.exponent
    Elkies28.K28Q058.datum373.root Elkies28.K28Q058.datum374.root Elkies28.K28Q058.datum375.root
    40990 40991 40992
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum373 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum373 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum373 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum373 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum373 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40990, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum374 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum374 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum374 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40991, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum375 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum375 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum375 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40992, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140497) =
      [(40990, 2), (40991, 2), (40992, 2)])

/-- Fully split scalar CSR row 140498, above 494413. -/
theorem row_140498 : ordinaryPi (FullData.A.row (140498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494413) := ⟨Elkies28.K28Q058.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140498 : Fin 149155) 494413
    Elkies28.K28Q058.datum382.translatedRoot Elkies28.K28Q058.datum383.translatedRoot Elkies28.K28Q058.datum384.translatedRoot
    Elkies28.K28Q058.datum382.exponent Elkies28.K28Q058.datum383.exponent Elkies28.K28Q058.datum384.exponent
    Elkies28.K28Q058.datum382.root Elkies28.K28Q058.datum383.root Elkies28.K28Q058.datum384.root
    40999 41000 41001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum382 ∈ Elkies28.K28C204.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum382 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hc))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum382 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨40999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum383 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum383 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum383 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum384 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum384 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum384 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140498) =
      [(40999, 2), (41000, 2), (41001, 2)])

/-- Fully split scalar CSR row 140499, above 494521. -/
theorem row_140499 : ordinaryPi (FullData.A.row (140499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494521) := ⟨Elkies28.K28Q058.datum388.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140499 : Fin 149155) 494521
    Elkies28.K28Q058.datum388.translatedRoot Elkies28.K28Q058.datum389.translatedRoot Elkies28.K28Q058.datum390.translatedRoot
    Elkies28.K28Q058.datum388.exponent Elkies28.K28Q058.datum389.exponent Elkies28.K28Q058.datum390.exponent
    Elkies28.K28Q058.datum388.root Elkies28.K28Q058.datum389.root Elkies28.K28Q058.datum390.root
    41005 41006 41007
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum388 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum388 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum388 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum388 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum388 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41005, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum389 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum389 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum389 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum390 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum390 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum390 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41007, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140499) =
      [(41005, 2), (41006, 2), (41007, 2)])

/-- Fully split scalar CSR row 140500, above 494567. -/
theorem row_140500 : ordinaryPi (FullData.A.row (140500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494567) := ⟨Elkies28.K28Q058.datum393.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140500 : Fin 149155) 494567
    Elkies28.K28Q058.datum393.translatedRoot Elkies28.K28Q058.datum394.translatedRoot Elkies28.K28Q058.datum395.translatedRoot
    Elkies28.K28Q058.datum393.exponent Elkies28.K28Q058.datum394.exponent Elkies28.K28Q058.datum395.exponent
    Elkies28.K28Q058.datum393.root Elkies28.K28Q058.datum394.root Elkies28.K28Q058.datum395.root
    41010 41011 41012
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum393 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum393 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum393 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum393 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum393 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41010, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum394 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum394 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum394 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum394 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum394 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41011, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum395 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum395 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum395 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum395 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum395 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41012, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140500) =
      [(41010, 2), (41011, 2), (41012, 2)])

/-- Fully split scalar CSR row 140501, above 494587. -/
theorem row_140501 : ordinaryPi (FullData.A.row (140501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494587) := ⟨Elkies28.K28Q058.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140501 : Fin 149155) 494587
    Elkies28.K28Q058.datum396.translatedRoot Elkies28.K28Q058.datum397.translatedRoot Elkies28.K28Q058.datum398.translatedRoot
    Elkies28.K28Q058.datum396.exponent Elkies28.K28Q058.datum397.exponent Elkies28.K28Q058.datum398.exponent
    Elkies28.K28Q058.datum396.root Elkies28.K28Q058.datum397.root Elkies28.K28Q058.datum398.root
    41013 41014 41015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum396 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum396 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum396 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum397 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum397 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum397 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum398 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum398 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum398 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q058.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140501) =
      [(41013, 2), (41014, 2), (41015, 2)])

/-- Fully split scalar CSR row 140502, above 494639. -/
theorem row_140502 : ordinaryPi (FullData.A.row (140502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494639) := ⟨Elkies28.K28Q059.datum001.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140502 : Fin 149155) 494639
    Elkies28.K28Q059.datum001.translatedRoot Elkies28.K28Q059.datum002.translatedRoot Elkies28.K28Q059.datum003.translatedRoot
    Elkies28.K28Q059.datum001.exponent Elkies28.K28Q059.datum002.exponent Elkies28.K28Q059.datum003.exponent
    Elkies28.K28Q059.datum001.root Elkies28.K28Q059.datum002.root Elkies28.K28Q059.datum003.root
    41018 41019 41020
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum001 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum001 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum001 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum001 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum001 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41018, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum002 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum002 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum002 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41019, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum003 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum003 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum003 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41020, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140502) =
      [(41018, 2), (41019, 2), (41020, 2)])

/-- Fully split scalar CSR row 140503, above 494677. -/
theorem row_140503 : ordinaryPi (FullData.A.row (140503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494677) := ⟨Elkies28.K28Q059.datum005.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140503 : Fin 149155) 494677
    Elkies28.K28Q059.datum005.translatedRoot Elkies28.K28Q059.datum006.translatedRoot Elkies28.K28Q059.datum007.translatedRoot
    Elkies28.K28Q059.datum005.exponent Elkies28.K28Q059.datum006.exponent Elkies28.K28Q059.datum007.exponent
    Elkies28.K28Q059.datum005.root Elkies28.K28Q059.datum006.root Elkies28.K28Q059.datum007.root
    41022 41023 41024
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum005 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum005 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum005 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41022, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum006 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum006 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum006 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum006 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum006 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41023, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum007 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum007 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum007 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41024, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140503) =
      [(41022, 2), (41023, 2), (41024, 2)])

/-- Fully split scalar CSR row 140504, above 494693. -/
theorem row_140504 : ordinaryPi (FullData.A.row (140504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494693) := ⟨Elkies28.K28Q059.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140504 : Fin 149155) 494693
    Elkies28.K28Q059.datum009.translatedRoot Elkies28.K28Q059.datum010.translatedRoot Elkies28.K28Q059.datum011.translatedRoot
    Elkies28.K28Q059.datum009.exponent Elkies28.K28Q059.datum010.exponent Elkies28.K28Q059.datum011.exponent
    Elkies28.K28Q059.datum009.root Elkies28.K28Q059.datum010.root Elkies28.K28Q059.datum011.root
    41026 41027 41028
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum009 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum009 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum009 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41026, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum010 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum010 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum010 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum011 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum011 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum011 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41028, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140504) =
      [(41026, 2), (41027, 2), (41028, 2)])

/-- Fully split scalar CSR row 140505, above 494719. -/
theorem row_140505 : ordinaryPi (FullData.A.row (140505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494719) := ⟨Elkies28.K28Q059.datum014.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140505 : Fin 149155) 494719
    Elkies28.K28Q059.datum014.translatedRoot Elkies28.K28Q059.datum015.translatedRoot Elkies28.K28Q059.datum016.translatedRoot
    Elkies28.K28Q059.datum014.exponent Elkies28.K28Q059.datum015.exponent Elkies28.K28Q059.datum016.exponent
    Elkies28.K28Q059.datum014.root Elkies28.K28Q059.datum015.root Elkies28.K28Q059.datum016.root
    41031 41032 41033
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum014 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum014 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum014 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum014 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum014 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41031, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum015 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum015 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum015 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41032, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum016 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum016 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum016 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41033, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140505) =
      [(41031, 2), (41032, 2), (41033, 2)])

/-- Fully split scalar CSR row 140506, above 494873. -/
theorem row_140506 : ordinaryPi (FullData.A.row (140506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494873) := ⟨Elkies28.K28Q059.datum027.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140506 : Fin 149155) 494873
    Elkies28.K28Q059.datum027.translatedRoot Elkies28.K28Q059.datum028.translatedRoot Elkies28.K28Q059.datum029.translatedRoot
    Elkies28.K28Q059.datum027.exponent Elkies28.K28Q059.datum028.exponent Elkies28.K28Q059.datum029.exponent
    Elkies28.K28Q059.datum027.root Elkies28.K28Q059.datum028.root Elkies28.K28Q059.datum029.root
    41044 41045 41046
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum027 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum027 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum027 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum027 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum027 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41044, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum028 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum028 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum028 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum028 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum028 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41045, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum029 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum029 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum029 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41046, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140506) =
      [(41044, 2), (41045, 2), (41046, 2)])

/-- Fully split scalar CSR row 140507, above 494903. -/
theorem row_140507 : ordinaryPi (FullData.A.row (140507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 494903) := ⟨Elkies28.K28Q059.datum030.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140507 : Fin 149155) 494903
    Elkies28.K28Q059.datum030.translatedRoot Elkies28.K28Q059.datum031.translatedRoot Elkies28.K28Q059.datum032.translatedRoot
    Elkies28.K28Q059.datum030.exponent Elkies28.K28Q059.datum031.exponent Elkies28.K28Q059.datum032.exponent
    Elkies28.K28Q059.datum030.root Elkies28.K28Q059.datum031.root Elkies28.K28Q059.datum032.root
    41047 41048 41049
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum030 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum030 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum030 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41047, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum031 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum031 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum031 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41048, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum032 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum032 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum032 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41049, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140507) =
      [(41047, 2), (41048, 2), (41049, 2)])

/-- Fully split scalar CSR row 140508, above 495041. -/
theorem row_140508 : ordinaryPi (FullData.A.row (140508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495041) := ⟨Elkies28.K28Q059.datum038.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140508 : Fin 149155) 495041
    Elkies28.K28Q059.datum038.translatedRoot Elkies28.K28Q059.datum039.translatedRoot Elkies28.K28Q059.datum040.translatedRoot
    Elkies28.K28Q059.datum038.exponent Elkies28.K28Q059.datum039.exponent Elkies28.K28Q059.datum040.exponent
    Elkies28.K28Q059.datum038.root Elkies28.K28Q059.datum039.root Elkies28.K28Q059.datum040.root
    41055 41056 41057
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum038 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum038 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum038 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41055, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum039 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum039 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum039 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum040 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum040 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum040 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41057, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140508) =
      [(41055, 2), (41056, 2), (41057, 2)])

/-- Fully split scalar CSR row 140509, above 495043. -/
theorem row_140509 : ordinaryPi (FullData.A.row (140509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495043) := ⟨Elkies28.K28Q059.datum041.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140509 : Fin 149155) 495043
    Elkies28.K28Q059.datum041.translatedRoot Elkies28.K28Q059.datum042.translatedRoot Elkies28.K28Q059.datum043.translatedRoot
    Elkies28.K28Q059.datum041.exponent Elkies28.K28Q059.datum042.exponent Elkies28.K28Q059.datum043.exponent
    Elkies28.K28Q059.datum041.root Elkies28.K28Q059.datum042.root Elkies28.K28Q059.datum043.root
    41058 41059 41060
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum041 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum041 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum041 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41058, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum042 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum042 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum042 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum042 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum042 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41059, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum043 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum043 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum043 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41060, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140509) =
      [(41058, 2), (41059, 2), (41060, 2)])

/-- Fully split scalar CSR row 140510, above 495119. -/
theorem row_140510 : ordinaryPi (FullData.A.row (140510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495119) := ⟨Elkies28.K28Q059.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140510 : Fin 149155) 495119
    Elkies28.K28Q059.datum047.translatedRoot Elkies28.K28Q059.datum048.translatedRoot Elkies28.K28Q059.datum049.translatedRoot
    Elkies28.K28Q059.datum047.exponent Elkies28.K28Q059.datum048.exponent Elkies28.K28Q059.datum049.exponent
    Elkies28.K28Q059.datum047.root Elkies28.K28Q059.datum048.root Elkies28.K28Q059.datum049.root
    41064 41065 41066
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum047 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum047 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum047 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41064, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum048 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum048 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum048 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum049 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum049 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum049 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41066, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140510) =
      [(41064, 2), (41065, 2), (41066, 2)])

/-- Fully split scalar CSR row 140511, above 495199. -/
theorem row_140511 : ordinaryPi (FullData.A.row (140511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495199) := ⟨Elkies28.K28Q059.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140511 : Fin 149155) 495199
    Elkies28.K28Q059.datum053.translatedRoot Elkies28.K28Q059.datum054.translatedRoot Elkies28.K28Q059.datum055.translatedRoot
    Elkies28.K28Q059.datum053.exponent Elkies28.K28Q059.datum054.exponent Elkies28.K28Q059.datum055.exponent
    Elkies28.K28Q059.datum053.root Elkies28.K28Q059.datum054.root Elkies28.K28Q059.datum055.root
    41070 41071 41072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum053 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum053 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum053 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum054 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum054 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum054 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum055 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum055 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum055 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140511) =
      [(41070, 2), (41071, 2), (41072, 2)])

/-- Fully split scalar CSR row 140512, above 495461. -/
theorem row_140512 : ordinaryPi (FullData.A.row (140512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495461) := ⟨Elkies28.K28Q059.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140512 : Fin 149155) 495461
    Elkies28.K28Q059.datum067.translatedRoot Elkies28.K28Q059.datum068.translatedRoot Elkies28.K28Q059.datum069.translatedRoot
    Elkies28.K28Q059.datum067.exponent Elkies28.K28Q059.datum068.exponent Elkies28.K28Q059.datum069.exponent
    Elkies28.K28Q059.datum067.root Elkies28.K28Q059.datum068.root Elkies28.K28Q059.datum069.root
    41084 41085 41086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum067 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum067 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum067 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum068 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum068 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum068 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum069 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum069 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum069 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140512) =
      [(41084, 2), (41085, 2), (41086, 2)])

/-- Fully split scalar CSR row 140513, above 495491. -/
theorem row_140513 : ordinaryPi (FullData.A.row (140513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495491) := ⟨Elkies28.K28Q059.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140513 : Fin 149155) 495491
    Elkies28.K28Q059.datum070.translatedRoot Elkies28.K28Q059.datum071.translatedRoot Elkies28.K28Q059.datum072.translatedRoot
    Elkies28.K28Q059.datum070.exponent Elkies28.K28Q059.datum071.exponent Elkies28.K28Q059.datum072.exponent
    Elkies28.K28Q059.datum070.root Elkies28.K28Q059.datum071.root Elkies28.K28Q059.datum072.root
    41087 41088 41089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum070 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum070 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum070 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum071 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum071 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum071 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum072 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum072 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum072 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140513) =
      [(41087, 2), (41088, 2), (41089, 2)])

/-- Fully split scalar CSR row 140514, above 495617. -/
theorem row_140514 : ordinaryPi (FullData.A.row (140514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495617) := ⟨Elkies28.K28Q059.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140514 : Fin 149155) 495617
    Elkies28.K28Q059.datum076.translatedRoot Elkies28.K28Q059.datum077.translatedRoot Elkies28.K28Q059.datum078.translatedRoot
    Elkies28.K28Q059.datum076.exponent Elkies28.K28Q059.datum077.exponent Elkies28.K28Q059.datum078.exponent
    Elkies28.K28Q059.datum076.root Elkies28.K28Q059.datum077.root Elkies28.K28Q059.datum078.root
    41093 41094 41095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum076 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum076 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum076 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum077 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum077 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum077 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum078 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum078 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum078 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140514) =
      [(41093, 2), (41094, 2), (41095, 2)])

/-- Fully split scalar CSR row 140515, above 495629. -/
theorem row_140515 : ordinaryPi (FullData.A.row (140515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495629) := ⟨Elkies28.K28Q059.datum080.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140515 : Fin 149155) 495629
    Elkies28.K28Q059.datum080.translatedRoot Elkies28.K28Q059.datum081.translatedRoot Elkies28.K28Q059.datum082.translatedRoot
    Elkies28.K28Q059.datum080.exponent Elkies28.K28Q059.datum081.exponent Elkies28.K28Q059.datum082.exponent
    Elkies28.K28Q059.datum080.root Elkies28.K28Q059.datum081.root Elkies28.K28Q059.datum082.root
    41097 41098 41099
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum080 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum080 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum080 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum081 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum081 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum081 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41098, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum082 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum082 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum082 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41099, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140515) =
      [(41097, 2), (41098, 2), (41099, 2)])

/-- Fully split scalar CSR row 140516, above 495637. -/
theorem row_140516 : ordinaryPi (FullData.A.row (140516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495637) := ⟨Elkies28.K28Q059.datum083.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140516 : Fin 149155) 495637
    Elkies28.K28Q059.datum083.translatedRoot Elkies28.K28Q059.datum084.translatedRoot Elkies28.K28Q059.datum085.translatedRoot
    Elkies28.K28Q059.datum083.exponent Elkies28.K28Q059.datum084.exponent Elkies28.K28Q059.datum085.exponent
    Elkies28.K28Q059.datum083.root Elkies28.K28Q059.datum084.root Elkies28.K28Q059.datum085.root
    41100 41101 41102
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum083 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum083 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum083 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41100, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum084 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum084 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum084 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41101, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum085 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum085 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum085 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum085 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum085 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41102, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140516) =
      [(41100, 2), (41101, 2), (41102, 2)])

/-- Fully split scalar CSR row 140517, above 495751. -/
theorem row_140517 : ordinaryPi (FullData.A.row (140517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495751) := ⟨Elkies28.K28Q059.datum090.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140517 : Fin 149155) 495751
    Elkies28.K28Q059.datum090.translatedRoot Elkies28.K28Q059.datum091.translatedRoot Elkies28.K28Q059.datum092.translatedRoot
    Elkies28.K28Q059.datum090.exponent Elkies28.K28Q059.datum091.exponent Elkies28.K28Q059.datum092.exponent
    Elkies28.K28Q059.datum090.root Elkies28.K28Q059.datum091.root Elkies28.K28Q059.datum092.root
    41107 41108 41109
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum090 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum090 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum090 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41107, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum091 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum091 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum091 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum092 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum092 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum092 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41109, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140517) =
      [(41107, 2), (41108, 2), (41109, 2)])

/-- Fully split scalar CSR row 140518, above 495799. -/
theorem row_140518 : ordinaryPi (FullData.A.row (140518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495799) := ⟨Elkies28.K28Q059.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140518 : Fin 149155) 495799
    Elkies28.K28Q059.datum096.translatedRoot Elkies28.K28Q059.datum097.translatedRoot Elkies28.K28Q059.datum098.translatedRoot
    Elkies28.K28Q059.datum096.exponent Elkies28.K28Q059.datum097.exponent Elkies28.K28Q059.datum098.exponent
    Elkies28.K28Q059.datum096.root Elkies28.K28Q059.datum097.root Elkies28.K28Q059.datum098.root
    41113 41114 41115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum096 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum096 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum096 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum097 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum097 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum097 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum098 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum098 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum098 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140518) =
      [(41113, 2), (41114, 2), (41115, 2)])

/-- Fully split scalar CSR row 140519, above 495821. -/
theorem row_140519 : ordinaryPi (FullData.A.row (140519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495821) := ⟨Elkies28.K28Q059.datum099.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140519 : Fin 149155) 495821
    Elkies28.K28Q059.datum099.translatedRoot Elkies28.K28Q059.datum100.translatedRoot Elkies28.K28Q059.datum101.translatedRoot
    Elkies28.K28Q059.datum099.exponent Elkies28.K28Q059.datum100.exponent Elkies28.K28Q059.datum101.exponent
    Elkies28.K28Q059.datum099.root Elkies28.K28Q059.datum100.root Elkies28.K28Q059.datum101.root
    41116 41117 41118
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum099 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum099 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum099 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum099 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum099 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41116, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum100 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum100 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum100 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum100 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum100 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41117, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum101 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum101 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum101 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41118, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140519) =
      [(41116, 2), (41117, 2), (41118, 2)])

/-- Fully split scalar CSR row 140520, above 495923. -/
theorem row_140520 : ordinaryPi (FullData.A.row (140520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495923) := ⟨Elkies28.K28Q059.datum106.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140520 : Fin 149155) 495923
    Elkies28.K28Q059.datum106.translatedRoot Elkies28.K28Q059.datum107.translatedRoot Elkies28.K28Q059.datum108.translatedRoot
    Elkies28.K28Q059.datum106.exponent Elkies28.K28Q059.datum107.exponent Elkies28.K28Q059.datum108.exponent
    Elkies28.K28Q059.datum106.root Elkies28.K28Q059.datum107.root Elkies28.K28Q059.datum108.root
    41123 41124 41125
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum106 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum106 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum106 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum106 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum106 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41123, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum107 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum107 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum107 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum107 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum107 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41124, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum108 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum108 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum108 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41125, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140520) =
      [(41123, 2), (41124, 2), (41125, 2)])

/-- Fully split scalar CSR row 140521, above 495947. -/
theorem row_140521 : ordinaryPi (FullData.A.row (140521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495947) := ⟨Elkies28.K28Q059.datum110.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140521 : Fin 149155) 495947
    Elkies28.K28Q059.datum110.translatedRoot Elkies28.K28Q059.datum111.translatedRoot Elkies28.K28Q059.datum112.translatedRoot
    Elkies28.K28Q059.datum110.exponent Elkies28.K28Q059.datum111.exponent Elkies28.K28Q059.datum112.exponent
    Elkies28.K28Q059.datum110.root Elkies28.K28Q059.datum111.root Elkies28.K28Q059.datum112.root
    41127 41128 41129
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum110 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum110 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum110 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41127, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum111 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum111 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum111 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum111 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum111 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41128, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum112 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum112 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum112 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum112 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum112 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41129, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140521) =
      [(41127, 2), (41128, 2), (41129, 2)])

/-- Fully split scalar CSR row 140522, above 495953. -/
theorem row_140522 : ordinaryPi (FullData.A.row (140522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495953) := ⟨Elkies28.K28Q059.datum113.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140522 : Fin 149155) 495953
    Elkies28.K28Q059.datum113.translatedRoot Elkies28.K28Q059.datum114.translatedRoot Elkies28.K28Q059.datum115.translatedRoot
    Elkies28.K28Q059.datum113.exponent Elkies28.K28Q059.datum114.exponent Elkies28.K28Q059.datum115.exponent
    Elkies28.K28Q059.datum113.root Elkies28.K28Q059.datum114.root Elkies28.K28Q059.datum115.root
    41130 41131 41132
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum113 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum113 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum113 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum113 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum113 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41130, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum114 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum114 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum114 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum114 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum114 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41131, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum115 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum115 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum115 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum115 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum115 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41132, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140522) =
      [(41130, 2), (41131, 2), (41132, 2)])

/-- Fully split scalar CSR row 140523, above 495973. -/
theorem row_140523 : ordinaryPi (FullData.A.row (140523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 495973) := ⟨Elkies28.K28Q059.datum116.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140523 : Fin 149155) 495973
    Elkies28.K28Q059.datum116.translatedRoot Elkies28.K28Q059.datum117.translatedRoot Elkies28.K28Q059.datum118.translatedRoot
    Elkies28.K28Q059.datum116.exponent Elkies28.K28Q059.datum117.exponent Elkies28.K28Q059.datum118.exponent
    Elkies28.K28Q059.datum116.root Elkies28.K28Q059.datum117.root Elkies28.K28Q059.datum118.root
    41133 41134 41135
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum116 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum116 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum116 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum116 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum116 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41133, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum117 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum117 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum117 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum117 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum117 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41134, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum118 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum118 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum118 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum118 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum118 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41135, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140523) =
      [(41133, 2), (41134, 2), (41135, 2)])

/-- Fully split scalar CSR row 140524, above 496063. -/
theorem row_140524 : ordinaryPi (FullData.A.row (140524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496063) := ⟨Elkies28.K28Q059.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140524 : Fin 149155) 496063
    Elkies28.K28Q059.datum123.translatedRoot Elkies28.K28Q059.datum124.translatedRoot Elkies28.K28Q059.datum125.translatedRoot
    Elkies28.K28Q059.datum123.exponent Elkies28.K28Q059.datum124.exponent Elkies28.K28Q059.datum125.exponent
    Elkies28.K28Q059.datum123.root Elkies28.K28Q059.datum124.root Elkies28.K28Q059.datum125.root
    41140 41141 41142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum123 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum123 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum123 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum124 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum124 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum124 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum125 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum125 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum125 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140524) =
      [(41140, 2), (41141, 2), (41142, 2)])

/-- Fully split scalar CSR row 140525, above 496073. -/
theorem row_140525 : ordinaryPi (FullData.A.row (140525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496073) := ⟨Elkies28.K28Q059.datum126.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140525 : Fin 149155) 496073
    Elkies28.K28Q059.datum126.translatedRoot Elkies28.K28Q059.datum127.translatedRoot Elkies28.K28Q059.datum128.translatedRoot
    Elkies28.K28Q059.datum126.exponent Elkies28.K28Q059.datum127.exponent Elkies28.K28Q059.datum128.exponent
    Elkies28.K28Q059.datum126.root Elkies28.K28Q059.datum127.root Elkies28.K28Q059.datum128.root
    41143 41144 41145
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum126 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum126 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum126 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum126 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum126 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41143, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum127 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum127 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum127 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum128 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum128 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum128 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41145, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140525) =
      [(41143, 2), (41144, 2), (41145, 2)])

/-- Fully split scalar CSR row 140526, above 496079. -/
theorem row_140526 : ordinaryPi (FullData.A.row (140526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496079) := ⟨Elkies28.K28Q059.datum129.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140526 : Fin 149155) 496079
    Elkies28.K28Q059.datum129.translatedRoot Elkies28.K28Q059.datum130.translatedRoot Elkies28.K28Q059.datum131.translatedRoot
    Elkies28.K28Q059.datum129.exponent Elkies28.K28Q059.datum130.exponent Elkies28.K28Q059.datum131.exponent
    Elkies28.K28Q059.datum129.root Elkies28.K28Q059.datum130.root Elkies28.K28Q059.datum131.root
    41146 41147 41148
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum129 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum129 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum129 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41146, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum130 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum130 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum130 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41147, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum131 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum131 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum131 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41148, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140526) =
      [(41146, 2), (41147, 2), (41148, 2)])

/-- Fully split scalar CSR row 140527, above 496259. -/
theorem row_140527 : ordinaryPi (FullData.A.row (140527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496259) := ⟨Elkies28.K28Q059.datum134.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140527 : Fin 149155) 496259
    Elkies28.K28Q059.datum134.translatedRoot Elkies28.K28Q059.datum135.translatedRoot Elkies28.K28Q059.datum136.translatedRoot
    Elkies28.K28Q059.datum134.exponent Elkies28.K28Q059.datum135.exponent Elkies28.K28Q059.datum136.exponent
    Elkies28.K28Q059.datum134.root Elkies28.K28Q059.datum135.root Elkies28.K28Q059.datum136.root
    41151 41152 41153
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum134 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum134 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum134 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum134 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum134 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41151, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum135 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum135 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum135 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41152, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum136 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum136 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum136 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41153, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140527) =
      [(41151, 2), (41152, 2), (41153, 2)])

/-- Fully split scalar CSR row 140528, above 496333. -/
theorem row_140528 : ordinaryPi (FullData.A.row (140528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496333) := ⟨Elkies28.K28Q059.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140528 : Fin 149155) 496333
    Elkies28.K28Q059.datum141.translatedRoot Elkies28.K28Q059.datum142.translatedRoot Elkies28.K28Q059.datum143.translatedRoot
    Elkies28.K28Q059.datum141.exponent Elkies28.K28Q059.datum142.exponent Elkies28.K28Q059.datum143.exponent
    Elkies28.K28Q059.datum141.root Elkies28.K28Q059.datum142.root Elkies28.K28Q059.datum143.root
    41158 41159 41160
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum141 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum141 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum141 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41158, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum142 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum142 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum142 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41159, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum143 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum143 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum143 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41160, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140528) =
      [(41158, 2), (41159, 2), (41160, 2)])

/-- Fully split scalar CSR row 140529, above 496453. -/
theorem row_140529 : ordinaryPi (FullData.A.row (140529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496453) := ⟨Elkies28.K28Q059.datum148.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140529 : Fin 149155) 496453
    Elkies28.K28Q059.datum148.translatedRoot Elkies28.K28Q059.datum149.translatedRoot Elkies28.K28Q059.datum150.translatedRoot
    Elkies28.K28Q059.datum148.exponent Elkies28.K28Q059.datum149.exponent Elkies28.K28Q059.datum150.exponent
    Elkies28.K28Q059.datum148.root Elkies28.K28Q059.datum149.root Elkies28.K28Q059.datum150.root
    41165 41166 41167
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum148 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum148 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum148 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41165, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum149 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum149 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum149 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41166, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum150 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum150 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum150 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41167, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140529) =
      [(41165, 2), (41166, 2), (41167, 2)])

/-- Fully split scalar CSR row 140530, above 496477. -/
theorem row_140530 : ordinaryPi (FullData.A.row (140530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496477) := ⟨Elkies28.K28Q059.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140530 : Fin 149155) 496477
    Elkies28.K28Q059.datum152.translatedRoot Elkies28.K28Q059.datum153.translatedRoot Elkies28.K28Q059.datum154.translatedRoot
    Elkies28.K28Q059.datum152.exponent Elkies28.K28Q059.datum153.exponent Elkies28.K28Q059.datum154.exponent
    Elkies28.K28Q059.datum152.root Elkies28.K28Q059.datum153.root Elkies28.K28Q059.datum154.root
    41169 41170 41171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum152 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum152 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum152 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum153 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum153 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum153 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum154 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum154 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum154 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140530) =
      [(41169, 2), (41170, 2), (41171, 2)])

/-- Fully split scalar CSR row 140531, above 496487. -/
theorem row_140531 : ordinaryPi (FullData.A.row (140531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496487) := ⟨Elkies28.K28Q059.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140531 : Fin 149155) 496487
    Elkies28.K28Q059.datum155.translatedRoot Elkies28.K28Q059.datum156.translatedRoot Elkies28.K28Q059.datum157.translatedRoot
    Elkies28.K28Q059.datum155.exponent Elkies28.K28Q059.datum156.exponent Elkies28.K28Q059.datum157.exponent
    Elkies28.K28Q059.datum155.root Elkies28.K28Q059.datum156.root Elkies28.K28Q059.datum157.root
    41172 41173 41174
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum155 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum155 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum155 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41172, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum156 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum156 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum156 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41173, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum157 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum157 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum157 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41174, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140531) =
      [(41172, 2), (41173, 2), (41174, 2)])

/-- Fully split scalar CSR row 140532, above 496579. -/
theorem row_140532 : ordinaryPi (FullData.A.row (140532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496579) := ⟨Elkies28.K28Q059.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140532 : Fin 149155) 496579
    Elkies28.K28Q059.datum160.translatedRoot Elkies28.K28Q059.datum161.translatedRoot Elkies28.K28Q059.datum162.translatedRoot
    Elkies28.K28Q059.datum160.exponent Elkies28.K28Q059.datum161.exponent Elkies28.K28Q059.datum162.exponent
    Elkies28.K28Q059.datum160.root Elkies28.K28Q059.datum161.root Elkies28.K28Q059.datum162.root
    41177 41178 41179
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum160 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum160 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum160 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41177, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum161 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum161 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum161 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41178, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum162 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum162 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum162 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41179, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140532) =
      [(41177, 2), (41178, 2), (41179, 2)])

/-- Fully split scalar CSR row 140533, above 496949. -/
theorem row_140533 : ordinaryPi (FullData.A.row (140533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496949) := ⟨Elkies28.K28Q059.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140533 : Fin 149155) 496949
    Elkies28.K28Q059.datum178.translatedRoot Elkies28.K28Q059.datum179.translatedRoot Elkies28.K28Q059.datum180.translatedRoot
    Elkies28.K28Q059.datum178.exponent Elkies28.K28Q059.datum179.exponent Elkies28.K28Q059.datum180.exponent
    Elkies28.K28Q059.datum178.root Elkies28.K28Q059.datum179.root Elkies28.K28Q059.datum180.root
    41195 41196 41197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum178 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum178 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum178 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum179 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum179 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum179 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum180 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum180 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum180 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140533) =
      [(41195, 2), (41196, 2), (41197, 2)])

/-- Fully split scalar CSR row 140534, above 496999. -/
theorem row_140534 : ordinaryPi (FullData.A.row (140534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 496999) := ⟨Elkies28.K28Q059.datum182.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140534 : Fin 149155) 496999
    Elkies28.K28Q059.datum182.translatedRoot Elkies28.K28Q059.datum183.translatedRoot Elkies28.K28Q059.datum184.translatedRoot
    Elkies28.K28Q059.datum182.exponent Elkies28.K28Q059.datum183.exponent Elkies28.K28Q059.datum184.exponent
    Elkies28.K28Q059.datum182.root Elkies28.K28Q059.datum183.root Elkies28.K28Q059.datum184.root
    41199 41200 41201
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum182 ∈ Elkies28.K28C205.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum182 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum182 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41199, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum183 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum183 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum183 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41200, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum184 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum184 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum184 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum184 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum184 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41201, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140534) =
      [(41199, 2), (41200, 2), (41201, 2)])

/-- Fully split scalar CSR row 140535, above 497011. -/
theorem row_140535 : ordinaryPi (FullData.A.row (140535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497011) := ⟨Elkies28.K28Q059.datum185.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140535 : Fin 149155) 497011
    Elkies28.K28Q059.datum185.translatedRoot Elkies28.K28Q059.datum186.translatedRoot Elkies28.K28Q059.datum187.translatedRoot
    Elkies28.K28Q059.datum185.exponent Elkies28.K28Q059.datum186.exponent Elkies28.K28Q059.datum187.exponent
    Elkies28.K28Q059.datum185.root Elkies28.K28Q059.datum186.root Elkies28.K28Q059.datum187.root
    41202 41203 41204
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum185 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum185 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum185 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum185 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum185 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41202, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum186 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum186 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum186 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum186 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum186 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41203, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum187 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum187 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum187 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41204, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140535) =
      [(41202, 2), (41203, 2), (41204, 2)])

/-- Fully split scalar CSR row 140536, above 497047. -/
theorem row_140536 : ordinaryPi (FullData.A.row (140536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497047) := ⟨Elkies28.K28Q059.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140536 : Fin 149155) 497047
    Elkies28.K28Q059.datum190.translatedRoot Elkies28.K28Q059.datum191.translatedRoot Elkies28.K28Q059.datum192.translatedRoot
    Elkies28.K28Q059.datum190.exponent Elkies28.K28Q059.datum191.exponent Elkies28.K28Q059.datum192.exponent
    Elkies28.K28Q059.datum190.root Elkies28.K28Q059.datum191.root Elkies28.K28Q059.datum192.root
    41207 41208 41209
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum190 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum190 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum190 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41207, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum191 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum191 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum191 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41208, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum192 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum192 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum192 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41209, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140536) =
      [(41207, 2), (41208, 2), (41209, 2)])

/-- Fully split scalar CSR row 140537, above 497051. -/
theorem row_140537 : ordinaryPi (FullData.A.row (140537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497051) := ⟨Elkies28.K28Q059.datum193.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140537 : Fin 149155) 497051
    Elkies28.K28Q059.datum193.translatedRoot Elkies28.K28Q059.datum194.translatedRoot Elkies28.K28Q059.datum195.translatedRoot
    Elkies28.K28Q059.datum193.exponent Elkies28.K28Q059.datum194.exponent Elkies28.K28Q059.datum195.exponent
    Elkies28.K28Q059.datum193.root Elkies28.K28Q059.datum194.root Elkies28.K28Q059.datum195.root
    41210 41211 41212
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum193 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum193 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum193 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum194 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum194 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum194 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41211, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum195 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨12, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum195 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum195 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum195 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum195 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41212, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140537) =
      [(41210, 2), (41211, 2), (41212, 2)])

/-- Fully split scalar CSR row 140538, above 497171. -/
theorem row_140538 : ordinaryPi (FullData.A.row (140538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497171) := ⟨Elkies28.K28Q059.datum201.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140538 : Fin 149155) 497171
    Elkies28.K28Q059.datum201.translatedRoot Elkies28.K28Q059.datum202.translatedRoot Elkies28.K28Q059.datum203.translatedRoot
    Elkies28.K28Q059.datum201.exponent Elkies28.K28Q059.datum202.exponent Elkies28.K28Q059.datum203.exponent
    Elkies28.K28Q059.datum201.root Elkies28.K28Q059.datum202.root Elkies28.K28Q059.datum203.root
    41218 41219 41220
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum201 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨18, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum201 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum201 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum201 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum201 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41218, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum202 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum202 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum202 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41219, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum203 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum203 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum203 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41220, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140538) =
      [(41218, 2), (41219, 2), (41220, 2)])

/-- Fully split scalar CSR row 140539, above 497257. -/
theorem row_140539 : ordinaryPi (FullData.A.row (140539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497257) := ⟨Elkies28.K28Q059.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140539 : Fin 149155) 497257
    Elkies28.K28Q059.datum204.translatedRoot Elkies28.K28Q059.datum205.translatedRoot Elkies28.K28Q059.datum206.translatedRoot
    Elkies28.K28Q059.datum204.exponent Elkies28.K28Q059.datum205.exponent Elkies28.K28Q059.datum206.exponent
    Elkies28.K28Q059.datum204.root Elkies28.K28Q059.datum205.root Elkies28.K28Q059.datum206.root
    41221 41222 41223
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum204 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum204 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum204 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41221, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum205 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum205 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum205 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41222, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum206 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum206 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum206 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41223, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140539) =
      [(41221, 2), (41222, 2), (41223, 2)])

/-- Fully split scalar CSR row 140540, above 497279. -/
theorem row_140540 : ordinaryPi (FullData.A.row (140540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497279) := ⟨Elkies28.K28Q059.datum208.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140540 : Fin 149155) 497279
    Elkies28.K28Q059.datum208.translatedRoot Elkies28.K28Q059.datum209.translatedRoot Elkies28.K28Q059.datum210.translatedRoot
    Elkies28.K28Q059.datum208.exponent Elkies28.K28Q059.datum209.exponent Elkies28.K28Q059.datum210.exponent
    Elkies28.K28Q059.datum208.root Elkies28.K28Q059.datum209.root Elkies28.K28Q059.datum210.root
    41225 41226 41227
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum208 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum208 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum208 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum209 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum209 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum209 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41226, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum210 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum210 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum210 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41227, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140540) =
      [(41225, 2), (41226, 2), (41227, 2)])

/-- Fully split scalar CSR row 140541, above 497291. -/
theorem row_140541 : ordinaryPi (FullData.A.row (140541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497291) := ⟨Elkies28.K28Q059.datum211.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140541 : Fin 149155) 497291
    Elkies28.K28Q059.datum211.translatedRoot Elkies28.K28Q059.datum212.translatedRoot Elkies28.K28Q059.datum213.translatedRoot
    Elkies28.K28Q059.datum211.exponent Elkies28.K28Q059.datum212.exponent Elkies28.K28Q059.datum213.exponent
    Elkies28.K28Q059.datum211.root Elkies28.K28Q059.datum212.root Elkies28.K28Q059.datum213.root
    41228 41229 41230
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum211 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum211 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum211 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41228, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum212 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum212 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum212 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum213 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum213 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum213 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41230, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140541) =
      [(41228, 2), (41229, 2), (41230, 2)])

/-- Fully split scalar CSR row 140542, above 497323. -/
theorem row_140542 : ordinaryPi (FullData.A.row (140542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497323) := ⟨Elkies28.K28Q059.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140542 : Fin 149155) 497323
    Elkies28.K28Q059.datum217.translatedRoot Elkies28.K28Q059.datum218.translatedRoot Elkies28.K28Q059.datum219.translatedRoot
    Elkies28.K28Q059.datum217.exponent Elkies28.K28Q059.datum218.exponent Elkies28.K28Q059.datum219.exponent
    Elkies28.K28Q059.datum217.root Elkies28.K28Q059.datum218.root Elkies28.K28Q059.datum219.root
    41234 41235 41236
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum217 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum217 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum217 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41234, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum218 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum218 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum218 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41235, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum219 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum219 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum219 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41236, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140542) =
      [(41234, 2), (41235, 2), (41236, 2)])

/-- Fully split scalar CSR row 140543, above 497351. -/
theorem row_140543 : ordinaryPi (FullData.A.row (140543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497351) := ⟨Elkies28.K28Q059.datum220.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140543 : Fin 149155) 497351
    Elkies28.K28Q059.datum220.translatedRoot Elkies28.K28Q059.datum221.translatedRoot Elkies28.K28Q059.datum222.translatedRoot
    Elkies28.K28Q059.datum220.exponent Elkies28.K28Q059.datum221.exponent Elkies28.K28Q059.datum222.exponent
    Elkies28.K28Q059.datum220.root Elkies28.K28Q059.datum221.root Elkies28.K28Q059.datum222.root
    41237 41238 41239
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum220 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum220 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum220 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41237, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum221 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum221 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum221 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41238, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum222 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum222 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum222 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41239, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140543) =
      [(41237, 2), (41238, 2), (41239, 2)])

/-- Fully split scalar CSR row 140544, above 497461. -/
theorem row_140544 : ordinaryPi (FullData.A.row (140544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497461) := ⟨Elkies28.K28Q059.datum224.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140544 : Fin 149155) 497461
    Elkies28.K28Q059.datum224.translatedRoot Elkies28.K28Q059.datum225.translatedRoot Elkies28.K28Q059.datum226.translatedRoot
    Elkies28.K28Q059.datum224.exponent Elkies28.K28Q059.datum225.exponent Elkies28.K28Q059.datum226.exponent
    Elkies28.K28Q059.datum224.root Elkies28.K28Q059.datum225.root Elkies28.K28Q059.datum226.root
    41241 41242 41243
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum224 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum224 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum224 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41241, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum225 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum225 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum225 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41242, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum226 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum226 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum226 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41243, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140544) =
      [(41241, 2), (41242, 2), (41243, 2)])

/-- Fully split scalar CSR row 140545, above 497491. -/
theorem row_140545 : ordinaryPi (FullData.A.row (140545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 497491) := ⟨Elkies28.K28Q059.datum228.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (140545 : Fin 149155) 497491
    Elkies28.K28Q059.datum228.translatedRoot Elkies28.K28Q059.datum229.translatedRoot Elkies28.K28Q059.datum230.translatedRoot
    Elkies28.K28Q059.datum228.exponent Elkies28.K28Q059.datum229.exponent Elkies28.K28Q059.datum230.exponent
    Elkies28.K28Q059.datum228.root Elkies28.K28Q059.datum229.root Elkies28.K28Q059.datum230.root
    41245 41246 41247
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum228 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum228 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum228 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41245, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum229 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum229 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum229 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41246, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum230 ∈ Elkies28.K28C206.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum230 ∈ Elkies28.K28T00N025.rawData := by
        rw [Elkies28.K28T00N025.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum230 ∈ Elkies28.K28T01N003.rawData := by
        rw [Elkies28.K28T01N003.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn)))))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q059.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm)))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨41247, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 140545) =
      [(41245, 2), (41246, 2), (41247, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
