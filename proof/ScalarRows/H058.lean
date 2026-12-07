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
/-- Fully split scalar CSR row 139446, above 412943. -/
theorem row_139446 : ordinaryPi (FullData.A.row (139446 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 412943) := ⟨Elkies28.K28Q043.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139446 : Fin 149155) 412943
    Elkies28.K28Q043.datum149.translatedRoot Elkies28.K28Q043.datum150.translatedRoot Elkies28.K28Q043.datum151.translatedRoot
    Elkies28.K28Q043.datum149.exponent Elkies28.K28Q043.datum150.exponent Elkies28.K28Q043.datum151.exponent
    Elkies28.K28Q043.datum149.root Elkies28.K28Q043.datum150.root Elkies28.K28Q043.datum151.root
    34766 34767 34768
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum149 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum149 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum149 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum150 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum150 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum150 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34767, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum151 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum151 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum151 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34768, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139446) =
      [(34766, 2), (34767, 2), (34768, 2)])

/-- Fully split scalar CSR row 139447, above 413053. -/
theorem row_139447 : ordinaryPi (FullData.A.row (139447 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413053) := ⟨Elkies28.K28Q043.datum155.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139447 : Fin 149155) 413053
    Elkies28.K28Q043.datum155.translatedRoot Elkies28.K28Q043.datum156.translatedRoot Elkies28.K28Q043.datum157.translatedRoot
    Elkies28.K28Q043.datum155.exponent Elkies28.K28Q043.datum156.exponent Elkies28.K28Q043.datum157.exponent
    Elkies28.K28Q043.datum155.root Elkies28.K28Q043.datum156.root Elkies28.K28Q043.datum157.root
    34772 34773 34774
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum155 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum155 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum155 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum155 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum155 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34772, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum156 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum156 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum156 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum156 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum156 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum157 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum157 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum157 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum157 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum157 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34774, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139447) =
      [(34772, 2), (34773, 2), (34774, 2)])

/-- Fully split scalar CSR row 139448, above 413087. -/
theorem row_139448 : ordinaryPi (FullData.A.row (139448 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413087) := ⟨Elkies28.K28Q043.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139448 : Fin 149155) 413087
    Elkies28.K28Q043.datum160.translatedRoot Elkies28.K28Q043.datum161.translatedRoot Elkies28.K28Q043.datum162.translatedRoot
    Elkies28.K28Q043.datum160.exponent Elkies28.K28Q043.datum161.exponent Elkies28.K28Q043.datum162.exponent
    Elkies28.K28Q043.datum160.root Elkies28.K28Q043.datum161.root Elkies28.K28Q043.datum162.root
    34777 34778 34779
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum160 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum160 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum160 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34777, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum161 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum161 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum161 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34778, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum162 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum162 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum162 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34779, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139448) =
      [(34777, 2), (34778, 2), (34779, 2)])

/-- Fully split scalar CSR row 139449, above 413111. -/
theorem row_139449 : ordinaryPi (FullData.A.row (139449 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413111) := ⟨Elkies28.K28Q043.datum165.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139449 : Fin 149155) 413111
    Elkies28.K28Q043.datum165.translatedRoot Elkies28.K28Q043.datum166.translatedRoot Elkies28.K28Q043.datum167.translatedRoot
    Elkies28.K28Q043.datum165.exponent Elkies28.K28Q043.datum166.exponent Elkies28.K28Q043.datum167.exponent
    Elkies28.K28Q043.datum165.root Elkies28.K28Q043.datum166.root Elkies28.K28Q043.datum167.root
    34782 34783 34784
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum165 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum165 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum165 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34782, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum166 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum166 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34783, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum167 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum167 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34784, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139449) =
      [(34782, 2), (34783, 2), (34784, 2)])

/-- Fully split scalar CSR row 139450, above 413183. -/
theorem row_139450 : ordinaryPi (FullData.A.row (139450 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413183) := ⟨Elkies28.K28Q043.datum172.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139450 : Fin 149155) 413183
    Elkies28.K28Q043.datum172.translatedRoot Elkies28.K28Q043.datum173.translatedRoot Elkies28.K28Q043.datum174.translatedRoot
    Elkies28.K28Q043.datum172.exponent Elkies28.K28Q043.datum173.exponent Elkies28.K28Q043.datum174.exponent
    Elkies28.K28Q043.datum172.root Elkies28.K28Q043.datum173.root Elkies28.K28Q043.datum174.root
    34789 34790 34791
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum172 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum172 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum172 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34789, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum173 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum173 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum173 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum173 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum173 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34790, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum174 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum174 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum174 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34791, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139450) =
      [(34789, 2), (34790, 2), (34791, 2)])

/-- Fully split scalar CSR row 139451, above 413251. -/
theorem row_139451 : ordinaryPi (FullData.A.row (139451 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413251) := ⟨Elkies28.K28Q043.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139451 : Fin 149155) 413251
    Elkies28.K28Q043.datum178.translatedRoot Elkies28.K28Q043.datum179.translatedRoot Elkies28.K28Q043.datum180.translatedRoot
    Elkies28.K28Q043.datum178.exponent Elkies28.K28Q043.datum179.exponent Elkies28.K28Q043.datum180.exponent
    Elkies28.K28Q043.datum178.root Elkies28.K28Q043.datum179.root Elkies28.K28Q043.datum180.root
    34795 34796 34797
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum178 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum178 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34795, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum179 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum179 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34796, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum180 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum180 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34797, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139451) =
      [(34795, 2), (34796, 2), (34797, 2)])

/-- Fully split scalar CSR row 139452, above 413267. -/
theorem row_139452 : ordinaryPi (FullData.A.row (139452 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413267) := ⟨Elkies28.K28Q043.datum181.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139452 : Fin 149155) 413267
    Elkies28.K28Q043.datum181.translatedRoot Elkies28.K28Q043.datum182.translatedRoot Elkies28.K28Q043.datum183.translatedRoot
    Elkies28.K28Q043.datum181.exponent Elkies28.K28Q043.datum182.exponent Elkies28.K28Q043.datum183.exponent
    Elkies28.K28Q043.datum181.root Elkies28.K28Q043.datum182.root Elkies28.K28Q043.datum183.root
    34798 34799 34800
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum181 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum181 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum181 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34798, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum182 ∈ Elkies28.K28C173.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum182 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum182 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34799, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum183 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum183 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum183 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum183 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum183 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34800, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139452) =
      [(34798, 2), (34799, 2), (34800, 2)])

/-- Fully split scalar CSR row 139453, above 413477. -/
theorem row_139453 : ordinaryPi (FullData.A.row (139453 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413477) := ⟨Elkies28.K28Q043.datum190.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139453 : Fin 149155) 413477
    Elkies28.K28Q043.datum190.translatedRoot Elkies28.K28Q043.datum191.translatedRoot Elkies28.K28Q043.datum192.translatedRoot
    Elkies28.K28Q043.datum190.exponent Elkies28.K28Q043.datum191.exponent Elkies28.K28Q043.datum192.exponent
    Elkies28.K28Q043.datum190.root Elkies28.K28Q043.datum191.root Elkies28.K28Q043.datum192.root
    34807 34808 34809
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum190 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum190 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum190 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum190 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum190 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34807, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum191 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum191 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum191 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34808, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum192 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum192 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34809, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139453) =
      [(34807, 2), (34808, 2), (34809, 2)])

/-- Fully split scalar CSR row 139454, above 413587. -/
theorem row_139454 : ordinaryPi (FullData.A.row (139454 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413587) := ⟨Elkies28.K28Q043.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139454 : Fin 149155) 413587
    Elkies28.K28Q043.datum197.translatedRoot Elkies28.K28Q043.datum198.translatedRoot Elkies28.K28Q043.datum199.translatedRoot
    Elkies28.K28Q043.datum197.exponent Elkies28.K28Q043.datum198.exponent Elkies28.K28Q043.datum199.exponent
    Elkies28.K28Q043.datum197.root Elkies28.K28Q043.datum198.root Elkies28.K28Q043.datum199.root
    34814 34815 34816
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum197 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum197 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34814, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum198 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum198 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34815, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum199 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum199 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34816, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139454) =
      [(34814, 2), (34815, 2), (34816, 2)])

/-- Fully split scalar CSR row 139455, above 413683. -/
theorem row_139455 : ordinaryPi (FullData.A.row (139455 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413683) := ⟨Elkies28.K28Q043.datum202.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139455 : Fin 149155) 413683
    Elkies28.K28Q043.datum202.translatedRoot Elkies28.K28Q043.datum203.translatedRoot Elkies28.K28Q043.datum204.translatedRoot
    Elkies28.K28Q043.datum202.exponent Elkies28.K28Q043.datum203.exponent Elkies28.K28Q043.datum204.exponent
    Elkies28.K28Q043.datum202.root Elkies28.K28Q043.datum203.root Elkies28.K28Q043.datum204.root
    34819 34820 34821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum202 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum202 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum202 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum202 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum202 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum203 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum203 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum203 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum203 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum203 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum204 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum204 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum204 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139455) =
      [(34819, 2), (34820, 2), (34821, 2)])

/-- Fully split scalar CSR row 139456, above 413711. -/
theorem row_139456 : ordinaryPi (FullData.A.row (139456 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413711) := ⟨Elkies28.K28Q043.datum206.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139456 : Fin 149155) 413711
    Elkies28.K28Q043.datum206.translatedRoot Elkies28.K28Q043.datum207.translatedRoot Elkies28.K28Q043.datum208.translatedRoot
    Elkies28.K28Q043.datum206.exponent Elkies28.K28Q043.datum207.exponent Elkies28.K28Q043.datum208.exponent
    Elkies28.K28Q043.datum206.root Elkies28.K28Q043.datum207.root Elkies28.K28Q043.datum208.root
    34823 34824 34825
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum206 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum206 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum206 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum207 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum207 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34824, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum208 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum208 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34825, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139456) =
      [(34823, 2), (34824, 2), (34825, 2)])

/-- Fully split scalar CSR row 139457, above 413713. -/
theorem row_139457 : ordinaryPi (FullData.A.row (139457 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413713) := ⟨Elkies28.K28Q043.datum209.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139457 : Fin 149155) 413713
    Elkies28.K28Q043.datum209.translatedRoot Elkies28.K28Q043.datum210.translatedRoot Elkies28.K28Q043.datum211.translatedRoot
    Elkies28.K28Q043.datum209.exponent Elkies28.K28Q043.datum210.exponent Elkies28.K28Q043.datum211.exponent
    Elkies28.K28Q043.datum209.root Elkies28.K28Q043.datum210.root Elkies28.K28Q043.datum211.root
    34826 34827 34828
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum209 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum209 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34826, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum210 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum210 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum210 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum211 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum211 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum211 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34828, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139457) =
      [(34826, 2), (34827, 2), (34828, 2)])

/-- Fully split scalar CSR row 139458, above 413759. -/
theorem row_139458 : ordinaryPi (FullData.A.row (139458 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413759) := ⟨Elkies28.K28Q043.datum214.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139458 : Fin 149155) 413759
    Elkies28.K28Q043.datum214.translatedRoot Elkies28.K28Q043.datum215.translatedRoot Elkies28.K28Q043.datum216.translatedRoot
    Elkies28.K28Q043.datum214.exponent Elkies28.K28Q043.datum215.exponent Elkies28.K28Q043.datum216.exponent
    Elkies28.K28Q043.datum214.root Elkies28.K28Q043.datum215.root Elkies28.K28Q043.datum216.root
    34831 34832 34833
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum214 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum214 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34831, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum215 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum215 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum215 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34832, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum216 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum216 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum216 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum216 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum216 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34833, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139458) =
      [(34831, 2), (34832, 2), (34833, 2)])

/-- Fully split scalar CSR row 139459, above 413783. -/
theorem row_139459 : ordinaryPi (FullData.A.row (139459 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413783) := ⟨Elkies28.K28Q043.datum218.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139459 : Fin 149155) 413783
    Elkies28.K28Q043.datum218.translatedRoot Elkies28.K28Q043.datum219.translatedRoot Elkies28.K28Q043.datum220.translatedRoot
    Elkies28.K28Q043.datum218.exponent Elkies28.K28Q043.datum219.exponent Elkies28.K28Q043.datum220.exponent
    Elkies28.K28Q043.datum218.root Elkies28.K28Q043.datum219.root Elkies28.K28Q043.datum220.root
    34835 34836 34837
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum218 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum218 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum218 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum219 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum219 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum219 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34836, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum220 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨37, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum220 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum220 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum220 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum220 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34837, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139459) =
      [(34835, 2), (34836, 2), (34837, 2)])

/-- Fully split scalar CSR row 139460, above 413849. -/
theorem row_139460 : ordinaryPi (FullData.A.row (139460 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413849) := ⟨Elkies28.K28Q043.datum222.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139460 : Fin 149155) 413849
    Elkies28.K28Q043.datum222.translatedRoot Elkies28.K28Q043.datum223.translatedRoot Elkies28.K28Q043.datum224.translatedRoot
    Elkies28.K28Q043.datum222.exponent Elkies28.K28Q043.datum223.exponent Elkies28.K28Q043.datum224.exponent
    Elkies28.K28Q043.datum222.root Elkies28.K28Q043.datum223.root Elkies28.K28Q043.datum224.root
    34839 34840 34841
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum222 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum222 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum222 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34839, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum223 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum223 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum223 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34840, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum224 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨41, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum224 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum224 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum224 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum224 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34841, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139460) =
      [(34839, 2), (34840, 2), (34841, 2)])

/-- Fully split scalar CSR row 139461, above 413863. -/
theorem row_139461 : ordinaryPi (FullData.A.row (139461 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413863) := ⟨Elkies28.K28Q043.datum225.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139461 : Fin 149155) 413863
    Elkies28.K28Q043.datum225.translatedRoot Elkies28.K28Q043.datum226.translatedRoot Elkies28.K28Q043.datum227.translatedRoot
    Elkies28.K28Q043.datum225.exponent Elkies28.K28Q043.datum226.exponent Elkies28.K28Q043.datum227.exponent
    Elkies28.K28Q043.datum225.root Elkies28.K28Q043.datum226.root Elkies28.K28Q043.datum227.root
    34842 34843 34844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum225 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum225 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum225 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum225 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum225 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum226 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum226 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum227 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum227 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139461) =
      [(34842, 2), (34843, 2), (34844, 2)])

/-- Fully split scalar CSR row 139462, above 413911. -/
theorem row_139462 : ordinaryPi (FullData.A.row (139462 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 413911) := ⟨Elkies28.K28Q043.datum232.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139462 : Fin 149155) 413911
    Elkies28.K28Q043.datum232.translatedRoot Elkies28.K28Q043.datum233.translatedRoot Elkies28.K28Q043.datum234.translatedRoot
    Elkies28.K28Q043.datum232.exponent Elkies28.K28Q043.datum233.exponent Elkies28.K28Q043.datum234.exponent
    Elkies28.K28Q043.datum232.root Elkies28.K28Q043.datum233.root Elkies28.K28Q043.datum234.root
    34849 34850 34851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum232 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum232 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum232 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum232 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum232 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum233 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum233 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum234 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum234 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139462) =
      [(34849, 2), (34850, 2), (34851, 2)])

/-- Fully split scalar CSR row 139463, above 414097. -/
theorem row_139463 : ordinaryPi (FullData.A.row (139463 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414097) := ⟨Elkies28.K28Q043.datum241.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139463 : Fin 149155) 414097
    Elkies28.K28Q043.datum241.translatedRoot Elkies28.K28Q043.datum242.translatedRoot Elkies28.K28Q043.datum243.translatedRoot
    Elkies28.K28Q043.datum241.exponent Elkies28.K28Q043.datum242.exponent Elkies28.K28Q043.datum243.exponent
    Elkies28.K28Q043.datum241.root Elkies28.K28Q043.datum242.root Elkies28.K28Q043.datum243.root
    34858 34859 34860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum241 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum241 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum242 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum242 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum243 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum243 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139463) =
      [(34858, 2), (34859, 2), (34860, 2)])

/-- Fully split scalar CSR row 139464, above 414109. -/
theorem row_139464 : ordinaryPi (FullData.A.row (139464 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414109) := ⟨Elkies28.K28Q043.datum246.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139464 : Fin 149155) 414109
    Elkies28.K28Q043.datum246.translatedRoot Elkies28.K28Q043.datum247.translatedRoot Elkies28.K28Q043.datum248.translatedRoot
    Elkies28.K28Q043.datum246.exponent Elkies28.K28Q043.datum247.exponent Elkies28.K28Q043.datum248.exponent
    Elkies28.K28Q043.datum246.root Elkies28.K28Q043.datum247.root Elkies28.K28Q043.datum248.root
    34863 34864 34865
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum246 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum246 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum246 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum246 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum246 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34863, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum247 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum247 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum247 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34864, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum248 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum248 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum248 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34865, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139464) =
      [(34863, 2), (34864, 2), (34865, 2)])

/-- Fully split scalar CSR row 139465, above 414157. -/
theorem row_139465 : ordinaryPi (FullData.A.row (139465 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414157) := ⟨Elkies28.K28Q043.datum250.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139465 : Fin 149155) 414157
    Elkies28.K28Q043.datum250.translatedRoot Elkies28.K28Q043.datum251.translatedRoot Elkies28.K28Q043.datum252.translatedRoot
    Elkies28.K28Q043.datum250.exponent Elkies28.K28Q043.datum251.exponent Elkies28.K28Q043.datum252.exponent
    Elkies28.K28Q043.datum250.root Elkies28.K28Q043.datum251.root Elkies28.K28Q043.datum252.root
    34867 34868 34869
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum250 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum250 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum250 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum250 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum250 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum251 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum251 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34868, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum252 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum252 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34869, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139465) =
      [(34867, 2), (34868, 2), (34869, 2)])

/-- Fully split scalar CSR row 139466, above 414199. -/
theorem row_139466 : ordinaryPi (FullData.A.row (139466 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414199) := ⟨Elkies28.K28Q043.datum254.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139466 : Fin 149155) 414199
    Elkies28.K28Q043.datum254.translatedRoot Elkies28.K28Q043.datum255.translatedRoot Elkies28.K28Q043.datum256.translatedRoot
    Elkies28.K28Q043.datum254.exponent Elkies28.K28Q043.datum255.exponent Elkies28.K28Q043.datum256.exponent
    Elkies28.K28Q043.datum254.root Elkies28.K28Q043.datum255.root Elkies28.K28Q043.datum256.root
    34871 34872 34873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum254 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum254 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum254 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum254 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum254 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum255 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum255 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum255 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum255 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum255 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum256 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum256 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum256 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum256 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum256 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139466) =
      [(34871, 2), (34872, 2), (34873, 2)])

/-- Fully split scalar CSR row 139467, above 414259. -/
theorem row_139467 : ordinaryPi (FullData.A.row (139467 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414259) := ⟨Elkies28.K28Q043.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139467 : Fin 149155) 414259
    Elkies28.K28Q043.datum259.translatedRoot Elkies28.K28Q043.datum260.translatedRoot Elkies28.K28Q043.datum261.translatedRoot
    Elkies28.K28Q043.datum259.exponent Elkies28.K28Q043.datum260.exponent Elkies28.K28Q043.datum261.exponent
    Elkies28.K28Q043.datum259.root Elkies28.K28Q043.datum260.root Elkies28.K28Q043.datum261.root
    34876 34877 34878
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum259 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum259 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34876, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum260 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum260 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34877, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum261 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum261 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34878, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139467) =
      [(34876, 2), (34877, 2), (34878, 2)])

/-- Fully split scalar CSR row 139468, above 414487. -/
theorem row_139468 : ordinaryPi (FullData.A.row (139468 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414487) := ⟨Elkies28.K28Q043.datum273.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139468 : Fin 149155) 414487
    Elkies28.K28Q043.datum273.translatedRoot Elkies28.K28Q043.datum274.translatedRoot Elkies28.K28Q043.datum275.translatedRoot
    Elkies28.K28Q043.datum273.exponent Elkies28.K28Q043.datum274.exponent Elkies28.K28Q043.datum275.exponent
    Elkies28.K28Q043.datum273.root Elkies28.K28Q043.datum274.root Elkies28.K28Q043.datum275.root
    34890 34891 34892
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum273 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum273 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum273 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum273 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum273 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum274 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum274 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum274 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum274 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum274 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34891, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum275 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨92, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum275 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum275 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum275 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum275 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34892, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139468) =
      [(34890, 2), (34891, 2), (34892, 2)])

/-- Fully split scalar CSR row 139469, above 414559. -/
theorem row_139469 : ordinaryPi (FullData.A.row (139469 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414559) := ⟨Elkies28.K28Q043.datum277.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139469 : Fin 149155) 414559
    Elkies28.K28Q043.datum277.translatedRoot Elkies28.K28Q043.datum278.translatedRoot Elkies28.K28Q043.datum279.translatedRoot
    Elkies28.K28Q043.datum277.exponent Elkies28.K28Q043.datum278.exponent Elkies28.K28Q043.datum279.exponent
    Elkies28.K28Q043.datum277.root Elkies28.K28Q043.datum278.root Elkies28.K28Q043.datum279.root
    34894 34895 34896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum277 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum277 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum277 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum277 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum277 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum278 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum278 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum278 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum278 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum278 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum279 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum279 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum279 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139469) =
      [(34894, 2), (34895, 2), (34896, 2)])

/-- Fully split scalar CSR row 139470, above 414691. -/
theorem row_139470 : ordinaryPi (FullData.A.row (139470 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414691) := ⟨Elkies28.K28Q043.datum286.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139470 : Fin 149155) 414691
    Elkies28.K28Q043.datum286.translatedRoot Elkies28.K28Q043.datum287.translatedRoot Elkies28.K28Q043.datum288.translatedRoot
    Elkies28.K28Q043.datum286.exponent Elkies28.K28Q043.datum287.exponent Elkies28.K28Q043.datum288.exponent
    Elkies28.K28Q043.datum286.root Elkies28.K28Q043.datum287.root Elkies28.K28Q043.datum288.root
    34903 34904 34905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum286 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum286 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum286 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum286 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum286 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum287 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum287 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum287 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum287 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum287 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum288 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum288 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum288 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum288 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum288 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139470) =
      [(34903, 2), (34904, 2), (34905, 2)])

/-- Fully split scalar CSR row 139471, above 414721. -/
theorem row_139471 : ordinaryPi (FullData.A.row (139471 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414721) := ⟨Elkies28.K28Q043.datum292.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139471 : Fin 149155) 414721
    Elkies28.K28Q043.datum292.translatedRoot Elkies28.K28Q043.datum293.translatedRoot Elkies28.K28Q043.datum294.translatedRoot
    Elkies28.K28Q043.datum292.exponent Elkies28.K28Q043.datum293.exponent Elkies28.K28Q043.datum294.exponent
    Elkies28.K28Q043.datum292.root Elkies28.K28Q043.datum293.root Elkies28.K28Q043.datum294.root
    34909 34910 34911
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum292 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum292 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34909, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum293 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum293 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34910, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum294 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum294 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum294 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34911, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139471) =
      [(34909, 2), (34910, 2), (34911, 2)])

/-- Fully split scalar CSR row 139472, above 414871. -/
theorem row_139472 : ordinaryPi (FullData.A.row (139472 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 414871) := ⟨Elkies28.K28Q043.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139472 : Fin 149155) 414871
    Elkies28.K28Q043.datum304.translatedRoot Elkies28.K28Q043.datum305.translatedRoot Elkies28.K28Q043.datum306.translatedRoot
    Elkies28.K28Q043.datum304.exponent Elkies28.K28Q043.datum305.exponent Elkies28.K28Q043.datum306.exponent
    Elkies28.K28Q043.datum304.root Elkies28.K28Q043.datum305.root Elkies28.K28Q043.datum306.root
    34921 34922 34923
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum304 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum304 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34921, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum305 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum305 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34922, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum306 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum306 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34923, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139472) =
      [(34921, 2), (34922, 2), (34923, 2)])

/-- Fully split scalar CSR row 139473, above 415013. -/
theorem row_139473 : ordinaryPi (FullData.A.row (139473 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415013) := ⟨Elkies28.K28Q043.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139473 : Fin 149155) 415013
    Elkies28.K28Q043.datum314.translatedRoot Elkies28.K28Q043.datum315.translatedRoot Elkies28.K28Q043.datum316.translatedRoot
    Elkies28.K28Q043.datum314.exponent Elkies28.K28Q043.datum315.exponent Elkies28.K28Q043.datum316.exponent
    Elkies28.K28Q043.datum314.root Elkies28.K28Q043.datum315.root Elkies28.K28Q043.datum316.root
    34931 34932 34933
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum314 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum314 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34931, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum315 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum315 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34932, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum316 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum316 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum316 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34933, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139473) =
      [(34931, 2), (34932, 2), (34933, 2)])

/-- Fully split scalar CSR row 139474, above 415031. -/
theorem row_139474 : ordinaryPi (FullData.A.row (139474 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415031) := ⟨Elkies28.K28Q043.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139474 : Fin 149155) 415031
    Elkies28.K28Q043.datum317.translatedRoot Elkies28.K28Q043.datum318.translatedRoot Elkies28.K28Q043.datum319.translatedRoot
    Elkies28.K28Q043.datum317.exponent Elkies28.K28Q043.datum318.exponent Elkies28.K28Q043.datum319.exponent
    Elkies28.K28Q043.datum317.root Elkies28.K28Q043.datum318.root Elkies28.K28Q043.datum319.root
    34934 34935 34936
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum317 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum317 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34934, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum318 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum318 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34935, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum319 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum319 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34936, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139474) =
      [(34934, 2), (34935, 2), (34936, 2)])

/-- Fully split scalar CSR row 139475, above 415097. -/
theorem row_139475 : ordinaryPi (FullData.A.row (139475 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415097) := ⟨Elkies28.K28Q043.datum322.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139475 : Fin 149155) 415097
    Elkies28.K28Q043.datum322.translatedRoot Elkies28.K28Q043.datum323.translatedRoot Elkies28.K28Q043.datum324.translatedRoot
    Elkies28.K28Q043.datum322.exponent Elkies28.K28Q043.datum323.exponent Elkies28.K28Q043.datum324.exponent
    Elkies28.K28Q043.datum322.root Elkies28.K28Q043.datum323.root Elkies28.K28Q043.datum324.root
    34939 34940 34941
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum322 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum322 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34939, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum323 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum323 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34940, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum324 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum324 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum324 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34941, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139475) =
      [(34939, 2), (34940, 2), (34941, 2)])

/-- Fully split scalar CSR row 139476, above 415153. -/
theorem row_139476 : ordinaryPi (FullData.A.row (139476 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415153) := ⟨Elkies28.K28Q043.datum328.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139476 : Fin 149155) 415153
    Elkies28.K28Q043.datum328.translatedRoot Elkies28.K28Q043.datum329.translatedRoot Elkies28.K28Q043.datum330.translatedRoot
    Elkies28.K28Q043.datum328.exponent Elkies28.K28Q043.datum329.exponent Elkies28.K28Q043.datum330.exponent
    Elkies28.K28Q043.datum328.root Elkies28.K28Q043.datum329.root Elkies28.K28Q043.datum330.root
    34945 34946 34947
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum328 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum328 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34945, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum329 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum329 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum329 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum329 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum329 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34946, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum330 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum330 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34947, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139476) =
      [(34945, 2), (34946, 2), (34947, 2)])

/-- Fully split scalar CSR row 139477, above 415187. -/
theorem row_139477 : ordinaryPi (FullData.A.row (139477 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415187) := ⟨Elkies28.K28Q043.datum331.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139477 : Fin 149155) 415187
    Elkies28.K28Q043.datum331.translatedRoot Elkies28.K28Q043.datum332.translatedRoot Elkies28.K28Q043.datum333.translatedRoot
    Elkies28.K28Q043.datum331.exponent Elkies28.K28Q043.datum332.exponent Elkies28.K28Q043.datum333.exponent
    Elkies28.K28Q043.datum331.root Elkies28.K28Q043.datum332.root Elkies28.K28Q043.datum333.root
    34948 34949 34950
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum331 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum331 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34948, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum332 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum332 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34949, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum333 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum333 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum333 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum333 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum333 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34950, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139477) =
      [(34948, 2), (34949, 2), (34950, 2)])

/-- Fully split scalar CSR row 139478, above 415201. -/
theorem row_139478 : ordinaryPi (FullData.A.row (139478 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415201) := ⟨Elkies28.K28Q043.datum334.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139478 : Fin 149155) 415201
    Elkies28.K28Q043.datum334.translatedRoot Elkies28.K28Q043.datum335.translatedRoot Elkies28.K28Q043.datum336.translatedRoot
    Elkies28.K28Q043.datum334.exponent Elkies28.K28Q043.datum335.exponent Elkies28.K28Q043.datum336.exponent
    Elkies28.K28Q043.datum334.root Elkies28.K28Q043.datum335.root Elkies28.K28Q043.datum336.root
    34951 34952 34953
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum334 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum334 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum334 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum334 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum334 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34951, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum335 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum335 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum335 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum335 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum335 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34952, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum336 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum336 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34953, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139478) =
      [(34951, 2), (34952, 2), (34953, 2)])

/-- Fully split scalar CSR row 139479, above 415273. -/
theorem row_139479 : ordinaryPi (FullData.A.row (139479 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415273) := ⟨Elkies28.K28Q043.datum338.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139479 : Fin 149155) 415273
    Elkies28.K28Q043.datum338.translatedRoot Elkies28.K28Q043.datum339.translatedRoot Elkies28.K28Q043.datum340.translatedRoot
    Elkies28.K28Q043.datum338.exponent Elkies28.K28Q043.datum339.exponent Elkies28.K28Q043.datum340.exponent
    Elkies28.K28Q043.datum338.root Elkies28.K28Q043.datum339.root Elkies28.K28Q043.datum340.root
    34955 34956 34957
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum338 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum338 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34955, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum339 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum339 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum339 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum339 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum339 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34956, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum340 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum340 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum340 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum340 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum340 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34957, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139479) =
      [(34955, 2), (34956, 2), (34957, 2)])

/-- Fully split scalar CSR row 139480, above 415409. -/
theorem row_139480 : ordinaryPi (FullData.A.row (139480 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415409) := ⟨Elkies28.K28Q043.datum342.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139480 : Fin 149155) 415409
    Elkies28.K28Q043.datum342.translatedRoot Elkies28.K28Q043.datum343.translatedRoot Elkies28.K28Q043.datum344.translatedRoot
    Elkies28.K28Q043.datum342.exponent Elkies28.K28Q043.datum343.exponent Elkies28.K28Q043.datum344.exponent
    Elkies28.K28Q043.datum342.root Elkies28.K28Q043.datum343.root Elkies28.K28Q043.datum344.root
    34959 34960 34961
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum342 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum342 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum342 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum342 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum342 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34959, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum343 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum343 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum343 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum343 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum343 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34960, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum344 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum344 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34961, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139480) =
      [(34959, 2), (34960, 2), (34961, 2)])

/-- Fully split scalar CSR row 139481, above 415523. -/
theorem row_139481 : ordinaryPi (FullData.A.row (139481 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415523) := ⟨Elkies28.K28Q043.datum352.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139481 : Fin 149155) 415523
    Elkies28.K28Q043.datum352.translatedRoot Elkies28.K28Q043.datum353.translatedRoot Elkies28.K28Q043.datum354.translatedRoot
    Elkies28.K28Q043.datum352.exponent Elkies28.K28Q043.datum353.exponent Elkies28.K28Q043.datum354.exponent
    Elkies28.K28Q043.datum352.root Elkies28.K28Q043.datum353.root Elkies28.K28Q043.datum354.root
    34969 34970 34971
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum352 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum352 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34969, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum353 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum353 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum353 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum353 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum353 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34970, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum354 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum354 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum354 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum354 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum354 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34971, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139481) =
      [(34969, 2), (34970, 2), (34971, 2)])

/-- Fully split scalar CSR row 139482, above 415553. -/
theorem row_139482 : ordinaryPi (FullData.A.row (139482 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415553) := ⟨Elkies28.K28Q043.datum355.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139482 : Fin 149155) 415553
    Elkies28.K28Q043.datum355.translatedRoot Elkies28.K28Q043.datum356.translatedRoot Elkies28.K28Q043.datum357.translatedRoot
    Elkies28.K28Q043.datum355.exponent Elkies28.K28Q043.datum356.exponent Elkies28.K28Q043.datum357.exponent
    Elkies28.K28Q043.datum355.root Elkies28.K28Q043.datum356.root Elkies28.K28Q043.datum357.root
    34972 34973 34974
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum355 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨172, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum355 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum355 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum355 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum355 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34972, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum356 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum356 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34973, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum357 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum357 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34974, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139482) =
      [(34972, 2), (34973, 2), (34974, 2)])

/-- Fully split scalar CSR row 139483, above 415559. -/
theorem row_139483 : ordinaryPi (FullData.A.row (139483 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415559) := ⟨Elkies28.K28Q043.datum358.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139483 : Fin 149155) 415559
    Elkies28.K28Q043.datum358.translatedRoot Elkies28.K28Q043.datum359.translatedRoot Elkies28.K28Q043.datum360.translatedRoot
    Elkies28.K28Q043.datum358.exponent Elkies28.K28Q043.datum359.exponent Elkies28.K28Q043.datum360.exponent
    Elkies28.K28Q043.datum358.root Elkies28.K28Q043.datum359.root Elkies28.K28Q043.datum360.root
    34975 34976 34977
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum358 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum358 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34975, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum359 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum359 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34976, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum360 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum360 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34977, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139483) =
      [(34975, 2), (34976, 2), (34977, 2)])

/-- Fully split scalar CSR row 139484, above 415567. -/
theorem row_139484 : ordinaryPi (FullData.A.row (139484 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415567) := ⟨Elkies28.K28Q043.datum361.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139484 : Fin 149155) 415567
    Elkies28.K28Q043.datum361.translatedRoot Elkies28.K28Q043.datum362.translatedRoot Elkies28.K28Q043.datum363.translatedRoot
    Elkies28.K28Q043.datum361.exponent Elkies28.K28Q043.datum362.exponent Elkies28.K28Q043.datum363.exponent
    Elkies28.K28Q043.datum361.root Elkies28.K28Q043.datum362.root Elkies28.K28Q043.datum363.root
    34978 34979 34980
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum361 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum361 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34978, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum362 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum362 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum362 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum362 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum362 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34979, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum363 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum363 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34980, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139484) =
      [(34978, 2), (34979, 2), (34980, 2)])

/-- Fully split scalar CSR row 139485, above 415609. -/
theorem row_139485 : ordinaryPi (FullData.A.row (139485 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415609) := ⟨Elkies28.K28Q043.datum366.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139485 : Fin 149155) 415609
    Elkies28.K28Q043.datum366.translatedRoot Elkies28.K28Q043.datum367.translatedRoot Elkies28.K28Q043.datum368.translatedRoot
    Elkies28.K28Q043.datum366.exponent Elkies28.K28Q043.datum367.exponent Elkies28.K28Q043.datum368.exponent
    Elkies28.K28Q043.datum366.root Elkies28.K28Q043.datum367.root Elkies28.K28Q043.datum368.root
    34983 34984 34985
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum366 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum366 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum366 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum366 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum366 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34983, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum367 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum367 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum367 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum367 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum367 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34984, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum368 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum368 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum368 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum368 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum368 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34985, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139485) =
      [(34983, 2), (34984, 2), (34985, 2)])

/-- Fully split scalar CSR row 139486, above 415631. -/
theorem row_139486 : ordinaryPi (FullData.A.row (139486 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415631) := ⟨Elkies28.K28Q043.datum370.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139486 : Fin 149155) 415631
    Elkies28.K28Q043.datum370.translatedRoot Elkies28.K28Q043.datum371.translatedRoot Elkies28.K28Q043.datum372.translatedRoot
    Elkies28.K28Q043.datum370.exponent Elkies28.K28Q043.datum371.exponent Elkies28.K28Q043.datum372.exponent
    Elkies28.K28Q043.datum370.root Elkies28.K28Q043.datum371.root Elkies28.K28Q043.datum372.root
    34987 34988 34989
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum370 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum370 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum370 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum370 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum370 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34987, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum371 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum371 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum371 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum371 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum371 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34988, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum372 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum372 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum372 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum372 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum372 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34989, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139486) =
      [(34987, 2), (34988, 2), (34989, 2)])

/-- Fully split scalar CSR row 139487, above 415787. -/
theorem row_139487 : ordinaryPi (FullData.A.row (139487 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415787) := ⟨Elkies28.K28Q043.datum382.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139487 : Fin 149155) 415787
    Elkies28.K28Q043.datum382.translatedRoot Elkies28.K28Q043.datum383.translatedRoot Elkies28.K28Q043.datum384.translatedRoot
    Elkies28.K28Q043.datum382.exponent Elkies28.K28Q043.datum383.exponent Elkies28.K28Q043.datum384.exponent
    Elkies28.K28Q043.datum382.root Elkies28.K28Q043.datum383.root Elkies28.K28Q043.datum384.root
    34999 35000 35001
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum382 ∈ Elkies28.K28C174.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum382 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum382 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum382 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum382 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨34999, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum383 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum383 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum383 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum383 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum383 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35000, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum384 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum384 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum384 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35001, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139487) =
      [(34999, 2), (35000, 2), (35001, 2)])

/-- Fully split scalar CSR row 139488, above 415799. -/
theorem row_139488 : ordinaryPi (FullData.A.row (139488 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415799) := ⟨Elkies28.K28Q043.datum385.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139488 : Fin 149155) 415799
    Elkies28.K28Q043.datum385.translatedRoot Elkies28.K28Q043.datum386.translatedRoot Elkies28.K28Q043.datum387.translatedRoot
    Elkies28.K28Q043.datum385.exponent Elkies28.K28Q043.datum386.exponent Elkies28.K28Q043.datum387.exponent
    Elkies28.K28Q043.datum385.root Elkies28.K28Q043.datum386.root Elkies28.K28Q043.datum387.root
    35002 35003 35004
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum385 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum385 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum385 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35002, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum386 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum386 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum386 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35003, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum387 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum387 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum387 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum387 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum387 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35004, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139488) =
      [(35002, 2), (35003, 2), (35004, 2)])

/-- Fully split scalar CSR row 139489, above 415823. -/
theorem row_139489 : ordinaryPi (FullData.A.row (139489 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415823) := ⟨Elkies28.K28Q043.datum389.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139489 : Fin 149155) 415823
    Elkies28.K28Q043.datum389.translatedRoot Elkies28.K28Q043.datum390.translatedRoot Elkies28.K28Q043.datum391.translatedRoot
    Elkies28.K28Q043.datum389.exponent Elkies28.K28Q043.datum390.exponent Elkies28.K28Q043.datum391.exponent
    Elkies28.K28Q043.datum389.root Elkies28.K28Q043.datum390.root Elkies28.K28Q043.datum391.root
    35006 35007 35008
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum389 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum389 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum389 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum389 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum389 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35006, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum390 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨7, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum390 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum390 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum390 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum390 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35007, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum391 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum391 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum391 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum391 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum391 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35008, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139489) =
      [(35006, 2), (35007, 2), (35008, 2)])

/-- Fully split scalar CSR row 139490, above 415979. -/
theorem row_139490 : ordinaryPi (FullData.A.row (139490 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 415979) := ⟨Elkies28.K28Q043.datum396.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139490 : Fin 149155) 415979
    Elkies28.K28Q043.datum396.translatedRoot Elkies28.K28Q043.datum397.translatedRoot Elkies28.K28Q043.datum398.translatedRoot
    Elkies28.K28Q043.datum396.exponent Elkies28.K28Q043.datum397.exponent Elkies28.K28Q043.datum398.exponent
    Elkies28.K28Q043.datum396.root Elkies28.K28Q043.datum397.root Elkies28.K28Q043.datum398.root
    35013 35014 35015
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum396 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨13, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum396 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum396 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum396 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum396 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35013, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum397 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum397 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum397 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum397 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum397 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35014, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum398 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum398 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum398 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum398 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum398 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35015, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139490) =
      [(35013, 2), (35014, 2), (35015, 2)])

/-- Fully split scalar CSR row 139491, above 416149. -/
theorem row_139491 : ordinaryPi (FullData.A.row (139491 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416149) := ⟨Elkies28.K28Q044.datum003.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139491 : Fin 149155) 416149
    Elkies28.K28Q044.datum003.translatedRoot Elkies28.K28Q044.datum004.translatedRoot Elkies28.K28Q044.datum005.translatedRoot
    Elkies28.K28Q044.datum003.exponent Elkies28.K28Q044.datum004.exponent Elkies28.K28Q044.datum005.exponent
    Elkies28.K28Q044.datum003.root Elkies28.K28Q044.datum004.root Elkies28.K28Q044.datum005.root
    35020 35021 35022
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum003 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum003 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum003 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35020, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum004 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum004 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum004 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35021, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum005 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum005 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum005 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum005 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum005 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35022, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139491) =
      [(35020, 2), (35021, 2), (35022, 2)])

/-- Fully split scalar CSR row 139492, above 416167. -/
theorem row_139492 : ordinaryPi (FullData.A.row (139492 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416167) := ⟨Elkies28.K28Q044.datum007.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139492 : Fin 149155) 416167
    Elkies28.K28Q044.datum007.translatedRoot Elkies28.K28Q044.datum008.translatedRoot Elkies28.K28Q044.datum009.translatedRoot
    Elkies28.K28Q044.datum007.exponent Elkies28.K28Q044.datum008.exponent Elkies28.K28Q044.datum009.exponent
    Elkies28.K28Q044.datum007.root Elkies28.K28Q044.datum008.root Elkies28.K28Q044.datum009.root
    35024 35025 35026
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum007 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum007 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum007 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum007 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum007 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35024, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum008 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum008 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum008 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum008 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum008 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35025, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum009 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum009 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum009 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35026, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139492) =
      [(35024, 2), (35025, 2), (35026, 2)])

/-- Fully split scalar CSR row 139493, above 416201. -/
theorem row_139493 : ordinaryPi (FullData.A.row (139493 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416201) := ⟨Elkies28.K28Q044.datum010.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139493 : Fin 149155) 416201
    Elkies28.K28Q044.datum010.translatedRoot Elkies28.K28Q044.datum011.translatedRoot Elkies28.K28Q044.datum012.translatedRoot
    Elkies28.K28Q044.datum010.exponent Elkies28.K28Q044.datum011.exponent Elkies28.K28Q044.datum012.exponent
    Elkies28.K28Q044.datum010.root Elkies28.K28Q044.datum011.root Elkies28.K28Q044.datum012.root
    35027 35028 35029
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum010 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum010 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum010 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35027, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum011 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum011 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum011 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35028, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum012 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum012 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum012 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum012 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum012 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35029, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139493) =
      [(35027, 2), (35028, 2), (35029, 2)])

/-- Fully split scalar CSR row 139494, above 416291. -/
theorem row_139494 : ordinaryPi (FullData.A.row (139494 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416291) := ⟨Elkies28.K28Q044.datum016.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139494 : Fin 149155) 416291
    Elkies28.K28Q044.datum016.translatedRoot Elkies28.K28Q044.datum017.translatedRoot Elkies28.K28Q044.datum018.translatedRoot
    Elkies28.K28Q044.datum016.exponent Elkies28.K28Q044.datum017.exponent Elkies28.K28Q044.datum018.exponent
    Elkies28.K28Q044.datum016.root Elkies28.K28Q044.datum017.root Elkies28.K28Q044.datum018.root
    35033 35034 35035
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum016 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum016 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum016 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35033, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum017 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum017 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum017 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35034, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum018 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum018 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum018 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum018 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum018 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35035, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139494) =
      [(35033, 2), (35034, 2), (35035, 2)])

/-- Fully split scalar CSR row 139495, above 416393. -/
theorem row_139495 : ordinaryPi (FullData.A.row (139495 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416393) := ⟨Elkies28.K28Q044.datum021.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139495 : Fin 149155) 416393
    Elkies28.K28Q044.datum021.translatedRoot Elkies28.K28Q044.datum022.translatedRoot Elkies28.K28Q044.datum023.translatedRoot
    Elkies28.K28Q044.datum021.exponent Elkies28.K28Q044.datum022.exponent Elkies28.K28Q044.datum023.exponent
    Elkies28.K28Q044.datum021.root Elkies28.K28Q044.datum022.root Elkies28.K28Q044.datum023.root
    35038 35039 35040
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum021 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum021 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum021 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum021 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum021 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35038, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum022 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum022 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum022 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum022 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum022 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35039, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum023 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum023 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum023 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum023 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum023 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35040, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139495) =
      [(35038, 2), (35039, 2), (35040, 2)])

/-- Fully split scalar CSR row 139496, above 416501. -/
theorem row_139496 : ordinaryPi (FullData.A.row (139496 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416501) := ⟨Elkies28.K28Q044.datum033.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139496 : Fin 149155) 416501
    Elkies28.K28Q044.datum033.translatedRoot Elkies28.K28Q044.datum034.translatedRoot Elkies28.K28Q044.datum035.translatedRoot
    Elkies28.K28Q044.datum033.exponent Elkies28.K28Q044.datum034.exponent Elkies28.K28Q044.datum035.exponent
    Elkies28.K28Q044.datum033.root Elkies28.K28Q044.datum034.root Elkies28.K28Q044.datum035.root
    35050 35051 35052
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum033 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum033 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum033 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35050, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum034 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum034 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum034 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35051, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum035 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum035 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum035 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum035 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum035 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35052, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139496) =
      [(35050, 2), (35051, 2), (35052, 2)])

/-- Fully split scalar CSR row 139497, above 416503. -/
theorem row_139497 : ordinaryPi (FullData.A.row (139497 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416503) := ⟨Elkies28.K28Q044.datum036.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139497 : Fin 149155) 416503
    Elkies28.K28Q044.datum036.translatedRoot Elkies28.K28Q044.datum037.translatedRoot Elkies28.K28Q044.datum038.translatedRoot
    Elkies28.K28Q044.datum036.exponent Elkies28.K28Q044.datum037.exponent Elkies28.K28Q044.datum038.exponent
    Elkies28.K28Q044.datum036.root Elkies28.K28Q044.datum037.root Elkies28.K28Q044.datum038.root
    35053 35054 35055
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum036 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum036 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum036 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum036 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum036 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35053, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum037 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum037 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum037 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum037 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum037 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35054, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum038 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨55, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum038 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum038 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum038 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum038 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35055, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139497) =
      [(35053, 2), (35054, 2), (35055, 2)])

/-- Fully split scalar CSR row 139498, above 416531. -/
theorem row_139498 : ordinaryPi (FullData.A.row (139498 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416531) := ⟨Elkies28.K28Q044.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139498 : Fin 149155) 416531
    Elkies28.K28Q044.datum039.translatedRoot Elkies28.K28Q044.datum040.translatedRoot Elkies28.K28Q044.datum041.translatedRoot
    Elkies28.K28Q044.datum039.exponent Elkies28.K28Q044.datum040.exponent Elkies28.K28Q044.datum041.exponent
    Elkies28.K28Q044.datum039.root Elkies28.K28Q044.datum040.root Elkies28.K28Q044.datum041.root
    35056 35057 35058
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum039 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum039 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum039 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35056, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum040 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum040 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum040 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35057, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum041 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum041 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum041 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35058, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139498) =
      [(35056, 2), (35057, 2), (35058, 2)])

/-- Fully split scalar CSR row 139499, above 416677. -/
theorem row_139499 : ordinaryPi (FullData.A.row (139499 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416677) := ⟨Elkies28.K28Q044.datum048.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139499 : Fin 149155) 416677
    Elkies28.K28Q044.datum048.translatedRoot Elkies28.K28Q044.datum049.translatedRoot Elkies28.K28Q044.datum050.translatedRoot
    Elkies28.K28Q044.datum048.exponent Elkies28.K28Q044.datum049.exponent Elkies28.K28Q044.datum050.exponent
    Elkies28.K28Q044.datum048.root Elkies28.K28Q044.datum049.root Elkies28.K28Q044.datum050.root
    35065 35066 35067
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum048 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum048 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum048 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35065, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum049 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum049 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum049 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35066, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum050 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum050 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum050 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum050 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum050 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35067, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139499) =
      [(35065, 2), (35066, 2), (35067, 2)])

/-- Fully split scalar CSR row 139500, above 416821. -/
theorem row_139500 : ordinaryPi (FullData.A.row (139500 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416821) := ⟨Elkies28.K28Q044.datum053.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139500 : Fin 149155) 416821
    Elkies28.K28Q044.datum053.translatedRoot Elkies28.K28Q044.datum054.translatedRoot Elkies28.K28Q044.datum055.translatedRoot
    Elkies28.K28Q044.datum053.exponent Elkies28.K28Q044.datum054.exponent Elkies28.K28Q044.datum055.exponent
    Elkies28.K28Q044.datum053.root Elkies28.K28Q044.datum054.root Elkies28.K28Q044.datum055.root
    35070 35071 35072
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum053 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum053 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum053 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35070, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum054 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum054 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum054 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35071, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum055 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum055 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum055 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35072, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139500) =
      [(35070, 2), (35071, 2), (35072, 2)])

/-- Fully split scalar CSR row 139501, above 416833. -/
theorem row_139501 : ordinaryPi (FullData.A.row (139501 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 416833) := ⟨Elkies28.K28Q044.datum056.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139501 : Fin 149155) 416833
    Elkies28.K28Q044.datum056.translatedRoot Elkies28.K28Q044.datum057.translatedRoot Elkies28.K28Q044.datum058.translatedRoot
    Elkies28.K28Q044.datum056.exponent Elkies28.K28Q044.datum057.exponent Elkies28.K28Q044.datum058.exponent
    Elkies28.K28Q044.datum056.root Elkies28.K28Q044.datum057.root Elkies28.K28Q044.datum058.root
    35073 35074 35075
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum056 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum056 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum056 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35073, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum057 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum057 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum057 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35074, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum058 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum058 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum058 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35075, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139501) =
      [(35073, 2), (35074, 2), (35075, 2)])

/-- Fully split scalar CSR row 139502, above 417019. -/
theorem row_139502 : ordinaryPi (FullData.A.row (139502 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417019) := ⟨Elkies28.K28Q044.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139502 : Fin 149155) 417019
    Elkies28.K28Q044.datum067.translatedRoot Elkies28.K28Q044.datum068.translatedRoot Elkies28.K28Q044.datum069.translatedRoot
    Elkies28.K28Q044.datum067.exponent Elkies28.K28Q044.datum068.exponent Elkies28.K28Q044.datum069.exponent
    Elkies28.K28Q044.datum067.root Elkies28.K28Q044.datum068.root Elkies28.K28Q044.datum069.root
    35084 35085 35086
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum067 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum067 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum067 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35084, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum068 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum068 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum068 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35085, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum069 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum069 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum069 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35086, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139502) =
      [(35084, 2), (35085, 2), (35086, 2)])

/-- Fully split scalar CSR row 139503, above 417037. -/
theorem row_139503 : ordinaryPi (FullData.A.row (139503 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417037) := ⟨Elkies28.K28Q044.datum070.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139503 : Fin 149155) 417037
    Elkies28.K28Q044.datum070.translatedRoot Elkies28.K28Q044.datum071.translatedRoot Elkies28.K28Q044.datum072.translatedRoot
    Elkies28.K28Q044.datum070.exponent Elkies28.K28Q044.datum071.exponent Elkies28.K28Q044.datum072.exponent
    Elkies28.K28Q044.datum070.root Elkies28.K28Q044.datum071.root Elkies28.K28Q044.datum072.root
    35087 35088 35089
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum070 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨87, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum070 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum070 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum070 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum070 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35087, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum071 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨88, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum071 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum071 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum071 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum071 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35088, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum072 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum072 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum072 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35089, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139503) =
      [(35087, 2), (35088, 2), (35089, 2)])

/-- Fully split scalar CSR row 139504, above 417127. -/
theorem row_139504 : ordinaryPi (FullData.A.row (139504 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417127) := ⟨Elkies28.K28Q044.datum076.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139504 : Fin 149155) 417127
    Elkies28.K28Q044.datum076.translatedRoot Elkies28.K28Q044.datum077.translatedRoot Elkies28.K28Q044.datum078.translatedRoot
    Elkies28.K28Q044.datum076.exponent Elkies28.K28Q044.datum077.exponent Elkies28.K28Q044.datum078.exponent
    Elkies28.K28Q044.datum076.root Elkies28.K28Q044.datum077.root Elkies28.K28Q044.datum078.root
    35093 35094 35095
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum076 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨93, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum076 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum076 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum076 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum076 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35093, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum077 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum077 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum077 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35094, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum078 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum078 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum078 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35095, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139504) =
      [(35093, 2), (35094, 2), (35095, 2)])

/-- Fully split scalar CSR row 139505, above 417169. -/
theorem row_139505 : ordinaryPi (FullData.A.row (139505 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417169) := ⟨Elkies28.K28Q044.datum079.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139505 : Fin 149155) 417169
    Elkies28.K28Q044.datum079.translatedRoot Elkies28.K28Q044.datum080.translatedRoot Elkies28.K28Q044.datum081.translatedRoot
    Elkies28.K28Q044.datum079.exponent Elkies28.K28Q044.datum080.exponent Elkies28.K28Q044.datum081.exponent
    Elkies28.K28Q044.datum079.root Elkies28.K28Q044.datum080.root Elkies28.K28Q044.datum081.root
    35096 35097 35098
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum079 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum079 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum079 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35096, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum080 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum080 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum080 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum080 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum080 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35097, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum081 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum081 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum081 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum081 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum081 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35098, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139505) =
      [(35096, 2), (35097, 2), (35098, 2)])

/-- Fully split scalar CSR row 139506, above 417283. -/
theorem row_139506 : ordinaryPi (FullData.A.row (139506 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417283) := ⟨Elkies28.K28Q044.datum088.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139506 : Fin 149155) 417283
    Elkies28.K28Q044.datum088.translatedRoot Elkies28.K28Q044.datum089.translatedRoot Elkies28.K28Q044.datum090.translatedRoot
    Elkies28.K28Q044.datum088.exponent Elkies28.K28Q044.datum089.exponent Elkies28.K28Q044.datum090.exponent
    Elkies28.K28Q044.datum088.root Elkies28.K28Q044.datum089.root Elkies28.K28Q044.datum090.root
    35105 35106 35107
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum088 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum088 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum088 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35105, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum089 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨106, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum089 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum089 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum089 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum089 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35106, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum090 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨107, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum090 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum090 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum090 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum090 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35107, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139506) =
      [(35105, 2), (35106, 2), (35107, 2)])

/-- Fully split scalar CSR row 139507, above 417293. -/
theorem row_139507 : ordinaryPi (FullData.A.row (139507 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417293) := ⟨Elkies28.K28Q044.datum091.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139507 : Fin 149155) 417293
    Elkies28.K28Q044.datum091.translatedRoot Elkies28.K28Q044.datum092.translatedRoot Elkies28.K28Q044.datum093.translatedRoot
    Elkies28.K28Q044.datum091.exponent Elkies28.K28Q044.datum092.exponent Elkies28.K28Q044.datum093.exponent
    Elkies28.K28Q044.datum091.root Elkies28.K28Q044.datum092.root Elkies28.K28Q044.datum093.root
    35108 35109 35110
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum091 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum091 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum091 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum091 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum091 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35108, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum092 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum092 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum092 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum092 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum092 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35109, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum093 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum093 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum093 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum093 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum093 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35110, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139507) =
      [(35108, 2), (35109, 2), (35110, 2)])

/-- Fully split scalar CSR row 139508, above 417331. -/
theorem row_139508 : ordinaryPi (FullData.A.row (139508 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417331) := ⟨Elkies28.K28Q044.datum096.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139508 : Fin 149155) 417331
    Elkies28.K28Q044.datum096.translatedRoot Elkies28.K28Q044.datum097.translatedRoot Elkies28.K28Q044.datum098.translatedRoot
    Elkies28.K28Q044.datum096.exponent Elkies28.K28Q044.datum097.exponent Elkies28.K28Q044.datum098.exponent
    Elkies28.K28Q044.datum096.root Elkies28.K28Q044.datum097.root Elkies28.K28Q044.datum098.root
    35113 35114 35115
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum096 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum096 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum096 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35113, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum097 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum097 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum097 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum097 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum097 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35114, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum098 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum098 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum098 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum098 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum098 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35115, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139508) =
      [(35113, 2), (35114, 2), (35115, 2)])

/-- Fully split scalar CSR row 139509, above 417751. -/
theorem row_139509 : ordinaryPi (FullData.A.row (139509 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417751) := ⟨Elkies28.K28Q044.datum123.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139509 : Fin 149155) 417751
    Elkies28.K28Q044.datum123.translatedRoot Elkies28.K28Q044.datum124.translatedRoot Elkies28.K28Q044.datum125.translatedRoot
    Elkies28.K28Q044.datum123.exponent Elkies28.K28Q044.datum124.exponent Elkies28.K28Q044.datum125.exponent
    Elkies28.K28Q044.datum123.root Elkies28.K28Q044.datum124.root Elkies28.K28Q044.datum125.root
    35140 35141 35142
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum123 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum123 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum123 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum123 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum123 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35140, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum124 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum124 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum124 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum124 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum124 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35141, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum125 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum125 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum125 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum125 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum125 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35142, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139509) =
      [(35140, 2), (35141, 2), (35142, 2)])

/-- Fully split scalar CSR row 139510, above 417793. -/
theorem row_139510 : ordinaryPi (FullData.A.row (139510 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417793) := ⟨Elkies28.K28Q044.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139510 : Fin 149155) 417793
    Elkies28.K28Q044.datum127.translatedRoot Elkies28.K28Q044.datum128.translatedRoot Elkies28.K28Q044.datum129.translatedRoot
    Elkies28.K28Q044.datum127.exponent Elkies28.K28Q044.datum128.exponent Elkies28.K28Q044.datum129.exponent
    Elkies28.K28Q044.datum127.root Elkies28.K28Q044.datum128.root Elkies28.K28Q044.datum129.root
    35144 35145 35146
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum127 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum127 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum127 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35144, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum128 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum128 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum128 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35145, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum129 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum129 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum129 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35146, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139510) =
      [(35144, 2), (35145, 2), (35146, 2)])

/-- Fully split scalar CSR row 139511, above 417953. -/
theorem row_139511 : ordinaryPi (FullData.A.row (139511 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 417953) := ⟨Elkies28.K28Q044.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139511 : Fin 149155) 417953
    Elkies28.K28Q044.datum138.translatedRoot Elkies28.K28Q044.datum139.translatedRoot Elkies28.K28Q044.datum140.translatedRoot
    Elkies28.K28Q044.datum138.exponent Elkies28.K28Q044.datum139.exponent Elkies28.K28Q044.datum140.exponent
    Elkies28.K28Q044.datum138.root Elkies28.K28Q044.datum139.root Elkies28.K28Q044.datum140.root
    35155 35156 35157
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum138 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum138 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum138 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35155, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum139 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum139 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum139 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35156, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum140 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum140 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum140 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35157, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139511) =
      [(35155, 2), (35156, 2), (35157, 2)])

/-- Fully split scalar CSR row 139512, above 418007. -/
theorem row_139512 : ordinaryPi (FullData.A.row (139512 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418007) := ⟨Elkies28.K28Q044.datum143.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139512 : Fin 149155) 418007
    Elkies28.K28Q044.datum143.translatedRoot Elkies28.K28Q044.datum144.translatedRoot Elkies28.K28Q044.datum145.translatedRoot
    Elkies28.K28Q044.datum143.exponent Elkies28.K28Q044.datum144.exponent Elkies28.K28Q044.datum145.exponent
    Elkies28.K28Q044.datum143.root Elkies28.K28Q044.datum144.root Elkies28.K28Q044.datum145.root
    35160 35161 35162
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum143 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum143 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum143 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35160, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum144 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum144 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum144 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum144 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum144 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35161, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum145 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum145 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum145 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35162, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139512) =
      [(35160, 2), (35161, 2), (35162, 2)])

/-- Fully split scalar CSR row 139513, above 418051. -/
theorem row_139513 : ordinaryPi (FullData.A.row (139513 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418051) := ⟨Elkies28.K28Q044.datum146.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139513 : Fin 149155) 418051
    Elkies28.K28Q044.datum146.translatedRoot Elkies28.K28Q044.datum147.translatedRoot Elkies28.K28Q044.datum148.translatedRoot
    Elkies28.K28Q044.datum146.exponent Elkies28.K28Q044.datum147.exponent Elkies28.K28Q044.datum148.exponent
    Elkies28.K28Q044.datum146.root Elkies28.K28Q044.datum147.root Elkies28.K28Q044.datum148.root
    35163 35164 35165
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum146 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum146 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum146 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35163, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum147 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum147 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum147 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35164, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum148 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum148 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum148 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum148 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum148 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35165, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139513) =
      [(35163, 2), (35164, 2), (35165, 2)])

/-- Fully split scalar CSR row 139514, above 418087. -/
theorem row_139514 : ordinaryPi (FullData.A.row (139514 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418087) := ⟨Elkies28.K28Q044.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139514 : Fin 149155) 418087
    Elkies28.K28Q044.datum152.translatedRoot Elkies28.K28Q044.datum153.translatedRoot Elkies28.K28Q044.datum154.translatedRoot
    Elkies28.K28Q044.datum152.exponent Elkies28.K28Q044.datum153.exponent Elkies28.K28Q044.datum154.exponent
    Elkies28.K28Q044.datum152.root Elkies28.K28Q044.datum153.root Elkies28.K28Q044.datum154.root
    35169 35170 35171
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum152 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum152 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum152 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35169, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum153 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum153 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum153 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35170, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum154 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum154 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum154 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35171, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139514) =
      [(35169, 2), (35170, 2), (35171, 2)])

/-- Fully split scalar CSR row 139515, above 418349. -/
theorem row_139515 : ordinaryPi (FullData.A.row (139515 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418349) := ⟨Elkies28.K28Q044.datum166.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139515 : Fin 149155) 418349
    Elkies28.K28Q044.datum166.translatedRoot Elkies28.K28Q044.datum167.translatedRoot Elkies28.K28Q044.datum168.translatedRoot
    Elkies28.K28Q044.datum166.exponent Elkies28.K28Q044.datum167.exponent Elkies28.K28Q044.datum168.exponent
    Elkies28.K28Q044.datum166.root Elkies28.K28Q044.datum167.root Elkies28.K28Q044.datum168.root
    35183 35184 35185
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum166 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨183, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum166 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum166 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum166 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum166 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35183, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum167 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨184, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum167 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum167 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum167 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum167 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35184, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum168 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨185, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum168 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum168 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum168 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum168 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35185, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139515) =
      [(35183, 2), (35184, 2), (35185, 2)])

/-- Fully split scalar CSR row 139516, above 418601. -/
theorem row_139516 : ordinaryPi (FullData.A.row (139516 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418601) := ⟨Elkies28.K28Q044.datum178.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139516 : Fin 149155) 418601
    Elkies28.K28Q044.datum178.translatedRoot Elkies28.K28Q044.datum179.translatedRoot Elkies28.K28Q044.datum180.translatedRoot
    Elkies28.K28Q044.datum178.exponent Elkies28.K28Q044.datum179.exponent Elkies28.K28Q044.datum180.exponent
    Elkies28.K28Q044.datum178.root Elkies28.K28Q044.datum179.root Elkies28.K28Q044.datum180.root
    35195 35196 35197
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum178 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum178 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum178 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum178 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum178 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35195, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum179 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum179 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum179 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum179 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum179 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35196, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum180 ∈ Elkies28.K28C175.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum180 ∈ Elkies28.K28T00N021.rawData := by
        rw [Elkies28.K28T00N021.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum180 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35197, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139516) =
      [(35195, 2), (35196, 2), (35197, 2)])

/-- Fully split scalar CSR row 139517, above 418751. -/
theorem row_139517 : ordinaryPi (FullData.A.row (139517 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418751) := ⟨Elkies28.K28Q044.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139517 : Fin 149155) 418751
    Elkies28.K28Q044.datum187.translatedRoot Elkies28.K28Q044.datum188.translatedRoot Elkies28.K28Q044.datum189.translatedRoot
    Elkies28.K28Q044.datum187.exponent Elkies28.K28Q044.datum188.exponent Elkies28.K28Q044.datum189.exponent
    Elkies28.K28Q044.datum187.root Elkies28.K28Q044.datum188.root Elkies28.K28Q044.datum189.root
    35204 35205 35206
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum187 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum187 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum187 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35204, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum188 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum188 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum188 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35205, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum189 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum189 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum189 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35206, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139517) =
      [(35204, 2), (35205, 2), (35206, 2)])

/-- Fully split scalar CSR row 139518, above 418813. -/
theorem row_139518 : ordinaryPi (FullData.A.row (139518 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418813) := ⟨Elkies28.K28Q044.datum192.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139518 : Fin 149155) 418813
    Elkies28.K28Q044.datum192.translatedRoot Elkies28.K28Q044.datum193.translatedRoot Elkies28.K28Q044.datum194.translatedRoot
    Elkies28.K28Q044.datum192.exponent Elkies28.K28Q044.datum193.exponent Elkies28.K28Q044.datum194.exponent
    Elkies28.K28Q044.datum192.root Elkies28.K28Q044.datum193.root Elkies28.K28Q044.datum194.root
    35209 35210 35211
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum192 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum192 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum192 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35209, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum193 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum193 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum193 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35210, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum194 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum194 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum194 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum194 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum194 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35211, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139518) =
      [(35209, 2), (35210, 2), (35211, 2)])

/-- Fully split scalar CSR row 139519, above 418861. -/
theorem row_139519 : ordinaryPi (FullData.A.row (139519 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418861) := ⟨Elkies28.K28Q044.datum197.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139519 : Fin 149155) 418861
    Elkies28.K28Q044.datum197.translatedRoot Elkies28.K28Q044.datum198.translatedRoot Elkies28.K28Q044.datum199.translatedRoot
    Elkies28.K28Q044.datum197.exponent Elkies28.K28Q044.datum198.exponent Elkies28.K28Q044.datum199.exponent
    Elkies28.K28Q044.datum197.root Elkies28.K28Q044.datum198.root Elkies28.K28Q044.datum199.root
    35214 35215 35216
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum197 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨14, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum197 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum197 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum197 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum197 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35214, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum198 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum198 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum198 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum198 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum198 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35215, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum199 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum199 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum199 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum199 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum199 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35216, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139519) =
      [(35214, 2), (35215, 2), (35216, 2)])

/-- Fully split scalar CSR row 139520, above 418961. -/
theorem row_139520 : ordinaryPi (FullData.A.row (139520 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418961) := ⟨Elkies28.K28Q044.datum207.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139520 : Fin 149155) 418961
    Elkies28.K28Q044.datum207.translatedRoot Elkies28.K28Q044.datum208.translatedRoot Elkies28.K28Q044.datum209.translatedRoot
    Elkies28.K28Q044.datum207.exponent Elkies28.K28Q044.datum208.exponent Elkies28.K28Q044.datum209.exponent
    Elkies28.K28Q044.datum207.root Elkies28.K28Q044.datum208.root Elkies28.K28Q044.datum209.root
    35224 35225 35226
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum207 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum207 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum207 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum207 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum207 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35224, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum208 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨25, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum208 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum208 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum208 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum208 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35225, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum209 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum209 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum209 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum209 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum209 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35226, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139520) =
      [(35224, 2), (35225, 2), (35226, 2)])

/-- Fully split scalar CSR row 139521, above 418993. -/
theorem row_139521 : ordinaryPi (FullData.A.row (139521 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 418993) := ⟨Elkies28.K28Q044.datum212.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139521 : Fin 149155) 418993
    Elkies28.K28Q044.datum212.translatedRoot Elkies28.K28Q044.datum213.translatedRoot Elkies28.K28Q044.datum214.translatedRoot
    Elkies28.K28Q044.datum212.exponent Elkies28.K28Q044.datum213.exponent Elkies28.K28Q044.datum214.exponent
    Elkies28.K28Q044.datum212.root Elkies28.K28Q044.datum213.root Elkies28.K28Q044.datum214.root
    35229 35230 35231
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum212 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum212 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum212 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35229, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum213 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum213 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum213 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35230, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum214 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum214 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum214 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35231, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139521) =
      [(35229, 2), (35230, 2), (35231, 2)])

/-- Fully split scalar CSR row 139522, above 419249. -/
theorem row_139522 : ordinaryPi (FullData.A.row (139522 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 419249) := ⟨Elkies28.K28Q044.datum226.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139522 : Fin 149155) 419249
    Elkies28.K28Q044.datum226.translatedRoot Elkies28.K28Q044.datum227.translatedRoot Elkies28.K28Q044.datum228.translatedRoot
    Elkies28.K28Q044.datum226.exponent Elkies28.K28Q044.datum227.exponent Elkies28.K28Q044.datum228.exponent
    Elkies28.K28Q044.datum226.root Elkies28.K28Q044.datum227.root Elkies28.K28Q044.datum228.root
    35243 35244 35245
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum226 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum226 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum226 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum226 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum226 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35243, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum227 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum227 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum227 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum227 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum227 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35244, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum228 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum228 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum228 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum228 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum228 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35245, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139522) =
      [(35243, 2), (35244, 2), (35245, 2)])

/-- Fully split scalar CSR row 139523, above 419303. -/
theorem row_139523 : ordinaryPi (FullData.A.row (139523 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 419303) := ⟨Elkies28.K28Q044.datum233.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139523 : Fin 149155) 419303
    Elkies28.K28Q044.datum233.translatedRoot Elkies28.K28Q044.datum234.translatedRoot Elkies28.K28Q044.datum235.translatedRoot
    Elkies28.K28Q044.datum233.exponent Elkies28.K28Q044.datum234.exponent Elkies28.K28Q044.datum235.exponent
    Elkies28.K28Q044.datum233.root Elkies28.K28Q044.datum234.root Elkies28.K28Q044.datum235.root
    35250 35251 35252
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum233 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum233 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum233 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum233 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum233 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35250, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum234 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum234 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum234 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum234 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum234 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35251, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum235 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum235 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum235 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35252, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139523) =
      [(35250, 2), (35251, 2), (35252, 2)])

/-- Fully split scalar CSR row 139524, above 419417. -/
theorem row_139524 : ordinaryPi (FullData.A.row (139524 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 419417) := ⟨Elkies28.K28Q044.datum239.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139524 : Fin 149155) 419417
    Elkies28.K28Q044.datum239.translatedRoot Elkies28.K28Q044.datum240.translatedRoot Elkies28.K28Q044.datum241.translatedRoot
    Elkies28.K28Q044.datum239.exponent Elkies28.K28Q044.datum240.exponent Elkies28.K28Q044.datum241.exponent
    Elkies28.K28Q044.datum239.root Elkies28.K28Q044.datum240.root Elkies28.K28Q044.datum241.root
    35256 35257 35258
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum239 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum239 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum239 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum239 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum239 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35256, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum240 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum240 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum240 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum240 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum240 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35257, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum241 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum241 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum241 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum241 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum241 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35258, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139524) =
      [(35256, 2), (35257, 2), (35258, 2)])

/-- Fully split scalar CSR row 139525, above 419429. -/
theorem row_139525 : ordinaryPi (FullData.A.row (139525 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 419429) := ⟨Elkies28.K28Q044.datum242.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139525 : Fin 149155) 419429
    Elkies28.K28Q044.datum242.translatedRoot Elkies28.K28Q044.datum243.translatedRoot Elkies28.K28Q044.datum244.translatedRoot
    Elkies28.K28Q044.datum242.exponent Elkies28.K28Q044.datum243.exponent Elkies28.K28Q044.datum244.exponent
    Elkies28.K28Q044.datum242.root Elkies28.K28Q044.datum243.root Elkies28.K28Q044.datum244.root
    35259 35260 35261
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum242 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum242 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum242 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum242 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum242 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35259, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum243 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum243 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum243 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35260, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum244 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum244 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum244 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35261, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139525) =
      [(35259, 2), (35260, 2), (35261, 2)])

/-- Fully split scalar CSR row 139526, above 419537. -/
theorem row_139526 : ordinaryPi (FullData.A.row (139526 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 419537) := ⟨Elkies28.K28Q044.datum251.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139526 : Fin 149155) 419537
    Elkies28.K28Q044.datum251.translatedRoot Elkies28.K28Q044.datum252.translatedRoot Elkies28.K28Q044.datum253.translatedRoot
    Elkies28.K28Q044.datum251.exponent Elkies28.K28Q044.datum252.exponent Elkies28.K28Q044.datum253.exponent
    Elkies28.K28Q044.datum251.root Elkies28.K28Q044.datum252.root Elkies28.K28Q044.datum253.root
    35268 35269 35270
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum251 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum251 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum251 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum251 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum251 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35268, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum252 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum252 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum252 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum252 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum252 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35269, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum253 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum253 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum253 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum253 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum253 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35270, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139526) =
      [(35268, 2), (35269, 2), (35270, 2)])

/-- Fully split scalar CSR row 139527, above 419603. -/
theorem row_139527 : ordinaryPi (FullData.A.row (139527 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 419603) := ⟨Elkies28.K28Q044.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139527 : Fin 149155) 419603
    Elkies28.K28Q044.datum259.translatedRoot Elkies28.K28Q044.datum260.translatedRoot Elkies28.K28Q044.datum261.translatedRoot
    Elkies28.K28Q044.datum259.exponent Elkies28.K28Q044.datum260.exponent Elkies28.K28Q044.datum261.exponent
    Elkies28.K28Q044.datum259.root Elkies28.K28Q044.datum260.root Elkies28.K28Q044.datum261.root
    35276 35277 35278
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum259 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum259 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum259 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35276, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum260 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum260 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum260 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35277, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum261 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum261 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum261 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35278, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139527) =
      [(35276, 2), (35277, 2), (35278, 2)])

/-- Fully split scalar CSR row 139528, above 419651. -/
theorem row_139528 : ordinaryPi (FullData.A.row (139528 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 419651) := ⟨Elkies28.K28Q044.datum264.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139528 : Fin 149155) 419651
    Elkies28.K28Q044.datum264.translatedRoot Elkies28.K28Q044.datum265.translatedRoot Elkies28.K28Q044.datum266.translatedRoot
    Elkies28.K28Q044.datum264.exponent Elkies28.K28Q044.datum265.exponent Elkies28.K28Q044.datum266.exponent
    Elkies28.K28Q044.datum264.root Elkies28.K28Q044.datum265.root Elkies28.K28Q044.datum266.root
    35281 35282 35283
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum264 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum264 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum264 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35281, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum265 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum265 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum265 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35282, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum266 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum266 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum266 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35283, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139528) =
      [(35281, 2), (35282, 2), (35283, 2)])

/-- Fully split scalar CSR row 139529, above 420269. -/
theorem row_139529 : ordinaryPi (FullData.A.row (139529 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420269) := ⟨Elkies28.K28Q044.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139529 : Fin 149155) 420269
    Elkies28.K28Q044.datum291.translatedRoot Elkies28.K28Q044.datum292.translatedRoot Elkies28.K28Q044.datum293.translatedRoot
    Elkies28.K28Q044.datum291.exponent Elkies28.K28Q044.datum292.exponent Elkies28.K28Q044.datum293.exponent
    Elkies28.K28Q044.datum291.root Elkies28.K28Q044.datum292.root Elkies28.K28Q044.datum293.root
    35308 35309 35310
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum291 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum291 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum291 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35308, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum292 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum292 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum292 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35309, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum293 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum293 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum293 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35310, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139529) =
      [(35308, 2), (35309, 2), (35310, 2)])

/-- Fully split scalar CSR row 139530, above 420313. -/
theorem row_139530 : ordinaryPi (FullData.A.row (139530 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420313) := ⟨Elkies28.K28Q044.datum297.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139530 : Fin 149155) 420313
    Elkies28.K28Q044.datum297.translatedRoot Elkies28.K28Q044.datum298.translatedRoot Elkies28.K28Q044.datum299.translatedRoot
    Elkies28.K28Q044.datum297.exponent Elkies28.K28Q044.datum298.exponent Elkies28.K28Q044.datum299.exponent
    Elkies28.K28Q044.datum297.root Elkies28.K28Q044.datum298.root Elkies28.K28Q044.datum299.root
    35314 35315 35316
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum297 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨114, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum297 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum297 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum297 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum297 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35314, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum298 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨115, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum298 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum298 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum298 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum298 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35315, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum299 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum299 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum299 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35316, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139530) =
      [(35314, 2), (35315, 2), (35316, 2)])

/-- Fully split scalar CSR row 139531, above 420331. -/
theorem row_139531 : ordinaryPi (FullData.A.row (139531 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420331) := ⟨Elkies28.K28Q044.datum301.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139531 : Fin 149155) 420331
    Elkies28.K28Q044.datum301.translatedRoot Elkies28.K28Q044.datum302.translatedRoot Elkies28.K28Q044.datum303.translatedRoot
    Elkies28.K28Q044.datum301.exponent Elkies28.K28Q044.datum302.exponent Elkies28.K28Q044.datum303.exponent
    Elkies28.K28Q044.datum301.root Elkies28.K28Q044.datum302.root Elkies28.K28Q044.datum303.root
    35318 35319 35320
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum301 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum301 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum301 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35318, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum302 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum302 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum302 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum302 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum302 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35319, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum303 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum303 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum303 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum303 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum303 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35320, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139531) =
      [(35318, 2), (35319, 2), (35320, 2)])

/-- Fully split scalar CSR row 139532, above 420349. -/
theorem row_139532 : ordinaryPi (FullData.A.row (139532 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420349) := ⟨Elkies28.K28Q044.datum304.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139532 : Fin 149155) 420349
    Elkies28.K28Q044.datum304.translatedRoot Elkies28.K28Q044.datum305.translatedRoot Elkies28.K28Q044.datum306.translatedRoot
    Elkies28.K28Q044.datum304.exponent Elkies28.K28Q044.datum305.exponent Elkies28.K28Q044.datum306.exponent
    Elkies28.K28Q044.datum304.root Elkies28.K28Q044.datum305.root Elkies28.K28Q044.datum306.root
    35321 35322 35323
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum304 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨121, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum304 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum304 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum304 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum304 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35321, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum305 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum305 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum305 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35322, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum306 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum306 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum306 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35323, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139532) =
      [(35321, 2), (35322, 2), (35323, 2)])

/-- Fully split scalar CSR row 139533, above 420467. -/
theorem row_139533 : ordinaryPi (FullData.A.row (139533 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420467) := ⟨Elkies28.K28Q044.datum310.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139533 : Fin 149155) 420467
    Elkies28.K28Q044.datum310.translatedRoot Elkies28.K28Q044.datum311.translatedRoot Elkies28.K28Q044.datum312.translatedRoot
    Elkies28.K28Q044.datum310.exponent Elkies28.K28Q044.datum311.exponent Elkies28.K28Q044.datum312.exponent
    Elkies28.K28Q044.datum310.root Elkies28.K28Q044.datum311.root Elkies28.K28Q044.datum312.root
    35327 35328 35329
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum310 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum310 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum310 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35327, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum311 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum311 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum311 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35328, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum312 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum312 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum312 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35329, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139533) =
      [(35327, 2), (35328, 2), (35329, 2)])

/-- Fully split scalar CSR row 139534, above 420479. -/
theorem row_139534 : ordinaryPi (FullData.A.row (139534 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420479) := ⟨Elkies28.K28Q044.datum313.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139534 : Fin 149155) 420479
    Elkies28.K28Q044.datum313.translatedRoot Elkies28.K28Q044.datum314.translatedRoot Elkies28.K28Q044.datum315.translatedRoot
    Elkies28.K28Q044.datum313.exponent Elkies28.K28Q044.datum314.exponent Elkies28.K28Q044.datum315.exponent
    Elkies28.K28Q044.datum313.root Elkies28.K28Q044.datum314.root Elkies28.K28Q044.datum315.root
    35330 35331 35332
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum313 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum313 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum313 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35330, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum314 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum314 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum314 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35331, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum315 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum315 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum315 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35332, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139534) =
      [(35330, 2), (35331, 2), (35332, 2)])

/-- Fully split scalar CSR row 139535, above 420503. -/
theorem row_139535 : ordinaryPi (FullData.A.row (139535 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420503) := ⟨Elkies28.K28Q044.datum317.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139535 : Fin 149155) 420503
    Elkies28.K28Q044.datum317.translatedRoot Elkies28.K28Q044.datum318.translatedRoot Elkies28.K28Q044.datum319.translatedRoot
    Elkies28.K28Q044.datum317.exponent Elkies28.K28Q044.datum318.exponent Elkies28.K28Q044.datum319.exponent
    Elkies28.K28Q044.datum317.root Elkies28.K28Q044.datum318.root Elkies28.K28Q044.datum319.root
    35334 35335 35336
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum317 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨134, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum317 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum317 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum317 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum317 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35334, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum318 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum318 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum318 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum318 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum318 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum319 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum319 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum319 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum319 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum319 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35336, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139535) =
      [(35334, 2), (35335, 2), (35336, 2)])

/-- Fully split scalar CSR row 139536, above 420569. -/
theorem row_139536 : ordinaryPi (FullData.A.row (139536 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420569) := ⟨Elkies28.K28Q044.datum321.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139536 : Fin 149155) 420569
    Elkies28.K28Q044.datum321.translatedRoot Elkies28.K28Q044.datum322.translatedRoot Elkies28.K28Q044.datum323.translatedRoot
    Elkies28.K28Q044.datum321.exponent Elkies28.K28Q044.datum322.exponent Elkies28.K28Q044.datum323.exponent
    Elkies28.K28Q044.datum321.root Elkies28.K28Q044.datum322.root Elkies28.K28Q044.datum323.root
    35338 35339 35340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum321 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum321 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum321 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum322 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum322 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum322 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum323 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum323 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum323 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum323 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum323 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139536) =
      [(35338, 2), (35339, 2), (35340, 2)])

/-- Fully split scalar CSR row 139537, above 420613. -/
theorem row_139537 : ordinaryPi (FullData.A.row (139537 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420613) := ⟨Elkies28.K28Q044.datum326.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139537 : Fin 149155) 420613
    Elkies28.K28Q044.datum326.translatedRoot Elkies28.K28Q044.datum327.translatedRoot Elkies28.K28Q044.datum328.translatedRoot
    Elkies28.K28Q044.datum326.exponent Elkies28.K28Q044.datum327.exponent Elkies28.K28Q044.datum328.exponent
    Elkies28.K28Q044.datum326.root Elkies28.K28Q044.datum327.root Elkies28.K28Q044.datum328.root
    35343 35344 35345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum326 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum326 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum326 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum327 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum327 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum327 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum327 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum327 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum328 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum328 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum328 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum328 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum328 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139537) =
      [(35343, 2), (35344, 2), (35345, 2)])

/-- Fully split scalar CSR row 139538, above 420677. -/
theorem row_139538 : ordinaryPi (FullData.A.row (139538 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420677) := ⟨Elkies28.K28Q044.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139538 : Fin 149155) 420677
    Elkies28.K28Q044.datum330.translatedRoot Elkies28.K28Q044.datum331.translatedRoot Elkies28.K28Q044.datum332.translatedRoot
    Elkies28.K28Q044.datum330.exponent Elkies28.K28Q044.datum331.exponent Elkies28.K28Q044.datum332.exponent
    Elkies28.K28Q044.datum330.root Elkies28.K28Q044.datum331.root Elkies28.K28Q044.datum332.root
    35347 35348 35349
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum330 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum330 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum330 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35347, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum331 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum331 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum331 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35348, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum332 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum332 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum332 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35349, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139538) =
      [(35347, 2), (35348, 2), (35349, 2)])

/-- Fully split scalar CSR row 139539, above 420779. -/
theorem row_139539 : ordinaryPi (FullData.A.row (139539 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420779) := ⟨Elkies28.K28Q044.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139539 : Fin 149155) 420779
    Elkies28.K28Q044.datum336.translatedRoot Elkies28.K28Q044.datum337.translatedRoot Elkies28.K28Q044.datum338.translatedRoot
    Elkies28.K28Q044.datum336.exponent Elkies28.K28Q044.datum337.exponent Elkies28.K28Q044.datum338.exponent
    Elkies28.K28Q044.datum336.root Elkies28.K28Q044.datum337.root Elkies28.K28Q044.datum338.root
    35353 35354 35355
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum336 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum336 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum336 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum337 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum337 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum337 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35354, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum338 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum338 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum338 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35355, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139539) =
      [(35353, 2), (35354, 2), (35355, 2)])

/-- Fully split scalar CSR row 139540, above 420967. -/
theorem row_139540 : ordinaryPi (FullData.A.row (139540 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420967) := ⟨Elkies28.K28Q044.datum344.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139540 : Fin 149155) 420967
    Elkies28.K28Q044.datum344.translatedRoot Elkies28.K28Q044.datum345.translatedRoot Elkies28.K28Q044.datum346.translatedRoot
    Elkies28.K28Q044.datum344.exponent Elkies28.K28Q044.datum345.exponent Elkies28.K28Q044.datum346.exponent
    Elkies28.K28Q044.datum344.root Elkies28.K28Q044.datum345.root Elkies28.K28Q044.datum346.root
    35361 35362 35363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum344 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum344 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum344 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum344 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum344 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum345 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum345 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum345 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum346 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum346 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum346 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139540) =
      [(35361, 2), (35362, 2), (35363, 2)])

/-- Fully split scalar CSR row 139541, above 420977. -/
theorem row_139541 : ordinaryPi (FullData.A.row (139541 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420977) := ⟨Elkies28.K28Q044.datum347.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139541 : Fin 149155) 420977
    Elkies28.K28Q044.datum347.translatedRoot Elkies28.K28Q044.datum348.translatedRoot Elkies28.K28Q044.datum349.translatedRoot
    Elkies28.K28Q044.datum347.exponent Elkies28.K28Q044.datum348.exponent Elkies28.K28Q044.datum349.exponent
    Elkies28.K28Q044.datum347.root Elkies28.K28Q044.datum348.root Elkies28.K28Q044.datum349.root
    35364 35365 35366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum347 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum347 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum347 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum348 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum348 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum348 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum349 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum349 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum349 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139541) =
      [(35364, 2), (35365, 2), (35366, 2)])

/-- Fully split scalar CSR row 139542, above 420997. -/
theorem row_139542 : ordinaryPi (FullData.A.row (139542 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 420997) := ⟨Elkies28.K28Q044.datum350.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139542 : Fin 149155) 420997
    Elkies28.K28Q044.datum350.translatedRoot Elkies28.K28Q044.datum351.translatedRoot Elkies28.K28Q044.datum352.translatedRoot
    Elkies28.K28Q044.datum350.exponent Elkies28.K28Q044.datum351.exponent Elkies28.K28Q044.datum352.exponent
    Elkies28.K28Q044.datum350.root Elkies28.K28Q044.datum351.root Elkies28.K28Q044.datum352.root
    35367 35368 35369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum350 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum350 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum350 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum351 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum351 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum351 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum351 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum351 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum352 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum352 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum352 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum352 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum352 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139542) =
      [(35367, 2), (35368, 2), (35369, 2)])

/-- Fully split scalar CSR row 139543, above 421049. -/
theorem row_139543 : ordinaryPi (FullData.A.row (139543 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421049) := ⟨Elkies28.K28Q044.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139543 : Fin 149155) 421049
    Elkies28.K28Q044.datum356.translatedRoot Elkies28.K28Q044.datum357.translatedRoot Elkies28.K28Q044.datum358.translatedRoot
    Elkies28.K28Q044.datum356.exponent Elkies28.K28Q044.datum357.exponent Elkies28.K28Q044.datum358.exponent
    Elkies28.K28Q044.datum356.root Elkies28.K28Q044.datum357.root Elkies28.K28Q044.datum358.root
    35373 35374 35375
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum356 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum356 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum356 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35373, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum357 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum357 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum357 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35374, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum358 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum358 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum358 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35375, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139543) =
      [(35373, 2), (35374, 2), (35375, 2)])

/-- Fully split scalar CSR row 139544, above 421081. -/
theorem row_139544 : ordinaryPi (FullData.A.row (139544 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421081) := ⟨Elkies28.K28Q044.datum359.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139544 : Fin 149155) 421081
    Elkies28.K28Q044.datum359.translatedRoot Elkies28.K28Q044.datum360.translatedRoot Elkies28.K28Q044.datum361.translatedRoot
    Elkies28.K28Q044.datum359.exponent Elkies28.K28Q044.datum360.exponent Elkies28.K28Q044.datum361.exponent
    Elkies28.K28Q044.datum359.root Elkies28.K28Q044.datum360.root Elkies28.K28Q044.datum361.root
    35376 35377 35378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum359 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum359 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum359 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum359 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum359 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum360 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum360 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum360 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum360 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum360 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum361 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum361 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum361 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum361 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum361 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139544) =
      [(35376, 2), (35377, 2), (35378, 2)])

/-- Fully split scalar CSR row 139545, above 421121. -/
theorem row_139545 : ordinaryPi (FullData.A.row (139545 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 421121) := ⟨Elkies28.K28Q044.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (139545 : Fin 149155) 421121
    Elkies28.K28Q044.datum363.translatedRoot Elkies28.K28Q044.datum364.translatedRoot Elkies28.K28Q044.datum365.translatedRoot
    Elkies28.K28Q044.datum363.exponent Elkies28.K28Q044.datum364.exponent Elkies28.K28Q044.datum365.exponent
    Elkies28.K28Q044.datum363.root Elkies28.K28Q044.datum364.root Elkies28.K28Q044.datum365.root
    35380 35381 35382
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum363 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum363 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum363 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum364 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum364 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum364 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35381, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum365 ∈ Elkies28.K28C176.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum365 ∈ Elkies28.K28T00N022.rawData := by
        rw [Elkies28.K28T00N022.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum365 ∈ Elkies28.K28T01N002.rawData := by
        rw [Elkies28.K28T01N002.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hn))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hm))))))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨35382, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 139545) =
      [(35380, 2), (35381, 2), (35382, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
