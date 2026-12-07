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
/-- Fully split scalar CSR row 147746, above 1081139. -/
theorem row_147746 : ordinaryPi (FullData.A.row (147746 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081139) := ⟨Elkies28.K28Z036.datum918.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147746 : Fin 149155) 1081139
    Elkies28.K28Z036.datum918.translatedRoot Elkies28.K28Z036.datum919.translatedRoot Elkies28.K28Z036.datum920.translatedRoot
    Elkies28.K28Z036.datum918.exponent Elkies28.K28Z036.datum919.exponent Elkies28.K28Z036.datum920.exponent
    Elkies28.K28Z036.datum918.root Elkies28.K28Z036.datum919.root Elkies28.K28Z036.datum920.root
    84335 84336 84337
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum918 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨135, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum918 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum918 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum918 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum918 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84335, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum919 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum919 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum919 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum919 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum919 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84336, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum920 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum920 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum920 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum920 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum920 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84337, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147746) =
      [(84335, 2), (84336, 2), (84337, 2)])

/-- Fully split scalar CSR row 147747, above 1081153. -/
theorem row_147747 : ordinaryPi (FullData.A.row (147747 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081153) := ⟨Elkies28.K28Z036.datum921.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147747 : Fin 149155) 1081153
    Elkies28.K28Z036.datum921.translatedRoot Elkies28.K28Z036.datum922.translatedRoot Elkies28.K28Z036.datum923.translatedRoot
    Elkies28.K28Z036.datum921.exponent Elkies28.K28Z036.datum922.exponent Elkies28.K28Z036.datum923.exponent
    Elkies28.K28Z036.datum921.root Elkies28.K28Z036.datum922.root Elkies28.K28Z036.datum923.root
    84338 84339 84340
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum921 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum921 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum921 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum921 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum921 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84338, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum922 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum922 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum922 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum922 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum922 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84339, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum923 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨140, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum923 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum923 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum923 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum923 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84340, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147747) =
      [(84338, 2), (84339, 2), (84340, 2)])

/-- Fully split scalar CSR row 147748, above 1081231. -/
theorem row_147748 : ordinaryPi (FullData.A.row (147748 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081231) := ⟨Elkies28.K28Z036.datum926.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147748 : Fin 149155) 1081231
    Elkies28.K28Z036.datum926.translatedRoot Elkies28.K28Z036.datum927.translatedRoot Elkies28.K28Z036.datum928.translatedRoot
    Elkies28.K28Z036.datum926.exponent Elkies28.K28Z036.datum927.exponent Elkies28.K28Z036.datum928.exponent
    Elkies28.K28Z036.datum926.root Elkies28.K28Z036.datum927.root Elkies28.K28Z036.datum928.root
    84343 84344 84345
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum926 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum926 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum926 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum926 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum926 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84343, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum927 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum927 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum927 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum927 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum927 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84344, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum928 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum928 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum928 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum928 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum928 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84345, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147748) =
      [(84343, 2), (84344, 2), (84345, 2)])

/-- Fully split scalar CSR row 147749, above 1081303. -/
theorem row_147749 : ordinaryPi (FullData.A.row (147749 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081303) := ⟨Elkies28.K28Z036.datum932.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147749 : Fin 149155) 1081303
    Elkies28.K28Z036.datum932.translatedRoot Elkies28.K28Z036.datum933.translatedRoot Elkies28.K28Z036.datum934.translatedRoot
    Elkies28.K28Z036.datum932.exponent Elkies28.K28Z036.datum933.exponent Elkies28.K28Z036.datum934.exponent
    Elkies28.K28Z036.datum932.root Elkies28.K28Z036.datum933.root Elkies28.K28Z036.datum934.root
    84349 84350 84351
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum932 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum932 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum932 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum932 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum932 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84349, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum933 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨150, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum933 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum933 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum933 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum933 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84350, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum934 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨151, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum934 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum934 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum934 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum934 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84351, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147749) =
      [(84349, 2), (84350, 2), (84351, 2)])

/-- Fully split scalar CSR row 147750, above 1081307. -/
theorem row_147750 : ordinaryPi (FullData.A.row (147750 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081307) := ⟨Elkies28.K28Z036.datum935.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147750 : Fin 149155) 1081307
    Elkies28.K28Z036.datum935.translatedRoot Elkies28.K28Z036.datum936.translatedRoot Elkies28.K28Z036.datum937.translatedRoot
    Elkies28.K28Z036.datum935.exponent Elkies28.K28Z036.datum936.exponent Elkies28.K28Z036.datum937.exponent
    Elkies28.K28Z036.datum935.root Elkies28.K28Z036.datum936.root Elkies28.K28Z036.datum937.root
    84352 84353 84354
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum935 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum935 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum935 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum935 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum935 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84352, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum936 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum936 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum936 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum936 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum936 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84353, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum937 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum937 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum937 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum937 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum937 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84354, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147750) =
      [(84352, 2), (84353, 2), (84354, 2)])

/-- Fully split scalar CSR row 147751, above 1081369. -/
theorem row_147751 : ordinaryPi (FullData.A.row (147751 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081369) := ⟨Elkies28.K28Z036.datum941.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147751 : Fin 149155) 1081369
    Elkies28.K28Z036.datum941.translatedRoot Elkies28.K28Z036.datum942.translatedRoot Elkies28.K28Z036.datum943.translatedRoot
    Elkies28.K28Z036.datum941.exponent Elkies28.K28Z036.datum942.exponent Elkies28.K28Z036.datum943.exponent
    Elkies28.K28Z036.datum941.root Elkies28.K28Z036.datum942.root Elkies28.K28Z036.datum943.root
    84358 84359 84360
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum941 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum941 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum941 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum941 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum941 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84358, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum942 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum942 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum942 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum942 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum942 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84359, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum943 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum943 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum943 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum943 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum943 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84360, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147751) =
      [(84358, 2), (84359, 2), (84360, 2)])

/-- Fully split scalar CSR row 147752, above 1081417. -/
theorem row_147752 : ordinaryPi (FullData.A.row (147752 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081417) := ⟨Elkies28.K28Z036.datum944.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147752 : Fin 149155) 1081417
    Elkies28.K28Z036.datum944.translatedRoot Elkies28.K28Z036.datum945.translatedRoot Elkies28.K28Z036.datum946.translatedRoot
    Elkies28.K28Z036.datum944.exponent Elkies28.K28Z036.datum945.exponent Elkies28.K28Z036.datum946.exponent
    Elkies28.K28Z036.datum944.root Elkies28.K28Z036.datum945.root Elkies28.K28Z036.datum946.root
    84361 84362 84363
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum944 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨161, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum944 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum944 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum944 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum944 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84361, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum945 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum945 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum945 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum945 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum945 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84362, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum946 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum946 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum946 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum946 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum946 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84363, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147752) =
      [(84361, 2), (84362, 2), (84363, 2)])

/-- Fully split scalar CSR row 147753, above 1081429. -/
theorem row_147753 : ordinaryPi (FullData.A.row (147753 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081429) := ⟨Elkies28.K28Z036.datum947.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147753 : Fin 149155) 1081429
    Elkies28.K28Z036.datum947.translatedRoot Elkies28.K28Z036.datum948.translatedRoot Elkies28.K28Z036.datum949.translatedRoot
    Elkies28.K28Z036.datum947.exponent Elkies28.K28Z036.datum948.exponent Elkies28.K28Z036.datum949.exponent
    Elkies28.K28Z036.datum947.root Elkies28.K28Z036.datum948.root Elkies28.K28Z036.datum949.root
    84364 84365 84366
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum947 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum947 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum947 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum947 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum947 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84364, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum948 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum948 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum948 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum948 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum948 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84365, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum949 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum949 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum949 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum949 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum949 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84366, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147753) =
      [(84364, 2), (84365, 2), (84366, 2)])

/-- Fully split scalar CSR row 147754, above 1081441. -/
theorem row_147754 : ordinaryPi (FullData.A.row (147754 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081441) := ⟨Elkies28.K28Z036.datum950.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147754 : Fin 149155) 1081441
    Elkies28.K28Z036.datum950.translatedRoot Elkies28.K28Z036.datum951.translatedRoot Elkies28.K28Z036.datum952.translatedRoot
    Elkies28.K28Z036.datum950.exponent Elkies28.K28Z036.datum951.exponent Elkies28.K28Z036.datum952.exponent
    Elkies28.K28Z036.datum950.root Elkies28.K28Z036.datum951.root Elkies28.K28Z036.datum952.root
    84367 84368 84369
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum950 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum950 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum950 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum950 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum950 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84367, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum951 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum951 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum951 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum951 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum951 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84368, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum952 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum952 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum952 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum952 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum952 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84369, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147754) =
      [(84367, 2), (84368, 2), (84369, 2)])

/-- Fully split scalar CSR row 147755, above 1081757. -/
theorem row_147755 : ordinaryPi (FullData.A.row (147755 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081757) := ⟨Elkies28.K28Z036.datum959.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147755 : Fin 149155) 1081757
    Elkies28.K28Z036.datum959.translatedRoot Elkies28.K28Z036.datum960.translatedRoot Elkies28.K28Z036.datum961.translatedRoot
    Elkies28.K28Z036.datum959.exponent Elkies28.K28Z036.datum960.exponent Elkies28.K28Z036.datum961.exponent
    Elkies28.K28Z036.datum959.root Elkies28.K28Z036.datum960.root Elkies28.K28Z036.datum961.root
    84376 84377 84378
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum959 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨176, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum959 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum959 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum959 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum959 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84376, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum960 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum960 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum960 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum960 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum960 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84377, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum961 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum961 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum961 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum961 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum961 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84378, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147755) =
      [(84376, 2), (84377, 2), (84378, 2)])

/-- Fully split scalar CSR row 147756, above 1081763. -/
theorem row_147756 : ordinaryPi (FullData.A.row (147756 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081763) := ⟨Elkies28.K28Z036.datum962.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147756 : Fin 149155) 1081763
    Elkies28.K28Z036.datum962.translatedRoot Elkies28.K28Z036.datum963.translatedRoot Elkies28.K28Z036.datum964.translatedRoot
    Elkies28.K28Z036.datum962.exponent Elkies28.K28Z036.datum963.exponent Elkies28.K28Z036.datum964.exponent
    Elkies28.K28Z036.datum962.root Elkies28.K28Z036.datum963.root Elkies28.K28Z036.datum964.root
    84379 84380 84381
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum962 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum962 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum962 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum962 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum962 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84379, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum963 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum963 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum963 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum963 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum963 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84380, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum964 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum964 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum964 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum964 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum964 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84381, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147756) =
      [(84379, 2), (84380, 2), (84381, 2)])

/-- Fully split scalar CSR row 147757, above 1081859. -/
theorem row_147757 : ordinaryPi (FullData.A.row (147757 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1081859) := ⟨Elkies28.K28Z036.datum972.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147757 : Fin 149155) 1081859
    Elkies28.K28Z036.datum972.translatedRoot Elkies28.K28Z036.datum973.translatedRoot Elkies28.K28Z036.datum974.translatedRoot
    Elkies28.K28Z036.datum972.exponent Elkies28.K28Z036.datum973.exponent Elkies28.K28Z036.datum974.exponent
    Elkies28.K28Z036.datum972.root Elkies28.K28Z036.datum973.root Elkies28.K28Z036.datum974.root
    84389 84390 84391
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum972 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum972 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum972 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum972 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum972 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84389, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum973 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨190, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum973 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum973 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum973 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum973 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84390, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum974 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum974 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum974 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum974 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum974 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84391, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147757) =
      [(84389, 2), (84390, 2), (84391, 2)])

/-- Fully split scalar CSR row 147758, above 1082017. -/
theorem row_147758 : ordinaryPi (FullData.A.row (147758 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1082017) := ⟨Elkies28.K28Z036.datum978.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147758 : Fin 149155) 1082017
    Elkies28.K28Z036.datum978.translatedRoot Elkies28.K28Z036.datum979.translatedRoot Elkies28.K28Z036.datum980.translatedRoot
    Elkies28.K28Z036.datum978.exponent Elkies28.K28Z036.datum979.exponent Elkies28.K28Z036.datum980.exponent
    Elkies28.K28Z036.datum978.root Elkies28.K28Z036.datum979.root Elkies28.K28Z036.datum980.root
    84395 84396 84397
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum978 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨195, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum978 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum978 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum978 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum978 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84395, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum979 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨196, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum979 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum979 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum979 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum979 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84396, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum980 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum980 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum980 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum980 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum980 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84397, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147758) =
      [(84395, 2), (84396, 2), (84397, 2)])

/-- Fully split scalar CSR row 147759, above 1082047. -/
theorem row_147759 : ordinaryPi (FullData.A.row (147759 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1082047) := ⟨Elkies28.K28Z036.datum982.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147759 : Fin 149155) 1082047
    Elkies28.K28Z036.datum982.translatedRoot Elkies28.K28Z036.datum983.translatedRoot Elkies28.K28Z036.datum984.translatedRoot
    Elkies28.K28Z036.datum982.exponent Elkies28.K28Z036.datum983.exponent Elkies28.K28Z036.datum984.exponent
    Elkies28.K28Z036.datum982.root Elkies28.K28Z036.datum983.root Elkies28.K28Z036.datum984.root
    84399 84400 84401
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum982 ∈ Elkies28.K28C421.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum982 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum982 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum982 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum982 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84399, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum983 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨0, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum983 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum983 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum983 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum983 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84400, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum984 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum984 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum984 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum984 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum984 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84401, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147759) =
      [(84399, 2), (84400, 2), (84401, 2)])

/-- Fully split scalar CSR row 147760, above 1082189. -/
theorem row_147760 : ordinaryPi (FullData.A.row (147760 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1082189) := ⟨Elkies28.K28Z036.datum992.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147760 : Fin 149155) 1082189
    Elkies28.K28Z036.datum992.translatedRoot Elkies28.K28Z036.datum993.translatedRoot Elkies28.K28Z036.datum994.translatedRoot
    Elkies28.K28Z036.datum992.exponent Elkies28.K28Z036.datum993.exponent Elkies28.K28Z036.datum994.exponent
    Elkies28.K28Z036.datum992.root Elkies28.K28Z036.datum993.root Elkies28.K28Z036.datum994.root
    84409 84410 84411
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum992 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum992 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum992 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum992 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum992 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84409, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum993 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum993 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum993 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum993 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum993 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84410, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum994 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨11, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum994 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum994 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum994 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum994 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84411, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147760) =
      [(84409, 2), (84410, 2), (84411, 2)])

/-- Fully split scalar CSR row 147761, above 1082317. -/
theorem row_147761 : ordinaryPi (FullData.A.row (147761 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1082317) := ⟨Elkies28.K28Z036.datum998.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147761 : Fin 149155) 1082317
    Elkies28.K28Z036.datum998.translatedRoot Elkies28.K28Z036.datum999.translatedRoot Elkies28.K28Z037.datum000.translatedRoot
    Elkies28.K28Z036.datum998.exponent Elkies28.K28Z036.datum999.exponent Elkies28.K28Z037.datum000.exponent
    Elkies28.K28Z036.datum998.root Elkies28.K28Z036.datum999.root Elkies28.K28Z037.datum000.root
    84415 84416 84417
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum998 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨15, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum998 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum998 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum998 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum998 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84415, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum999 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨16, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum999 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum999 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum999 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum999 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84416, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum000 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨17, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum000 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum000 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum000 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum000 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84417, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147761) =
      [(84415, 2), (84416, 2), (84417, 2)])

/-- Fully split scalar CSR row 147762, above 1082369. -/
theorem row_147762 : ordinaryPi (FullData.A.row (147762 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1082369) := ⟨Elkies28.K28Z037.datum002.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147762 : Fin 149155) 1082369
    Elkies28.K28Z037.datum002.translatedRoot Elkies28.K28Z037.datum003.translatedRoot Elkies28.K28Z037.datum004.translatedRoot
    Elkies28.K28Z037.datum002.exponent Elkies28.K28Z037.datum003.exponent Elkies28.K28Z037.datum004.exponent
    Elkies28.K28Z037.datum002.root Elkies28.K28Z037.datum003.root Elkies28.K28Z037.datum004.root
    84419 84420 84421
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum002 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum002 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum002 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum002 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum002 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84419, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum003 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum003 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum003 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum003 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum003 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84420, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum004 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum004 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum004 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum004 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum004 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84421, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147762) =
      [(84419, 2), (84420, 2), (84421, 2)])

/-- Fully split scalar CSR row 147763, above 1082491. -/
theorem row_147763 : ordinaryPi (FullData.A.row (147763 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1082491) := ⟨Elkies28.K28Z037.datum009.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147763 : Fin 149155) 1082491
    Elkies28.K28Z037.datum009.translatedRoot Elkies28.K28Z037.datum010.translatedRoot Elkies28.K28Z037.datum011.translatedRoot
    Elkies28.K28Z037.datum009.exponent Elkies28.K28Z037.datum010.exponent Elkies28.K28Z037.datum011.exponent
    Elkies28.K28Z037.datum009.root Elkies28.K28Z037.datum010.root Elkies28.K28Z037.datum011.root
    84426 84427 84428
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum009 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨26, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum009 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum009 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum009 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum009 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84426, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum010 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum010 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum010 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum010 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum010 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84427, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum011 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum011 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum011 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum011 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum011 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84428, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147763) =
      [(84426, 2), (84427, 2), (84428, 2)])

/-- Fully split scalar CSR row 147764, above 1082593. -/
theorem row_147764 : ordinaryPi (FullData.A.row (147764 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1082593) := ⟨Elkies28.K28Z037.datum015.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147764 : Fin 149155) 1082593
    Elkies28.K28Z037.datum015.translatedRoot Elkies28.K28Z037.datum016.translatedRoot Elkies28.K28Z037.datum017.translatedRoot
    Elkies28.K28Z037.datum015.exponent Elkies28.K28Z037.datum016.exponent Elkies28.K28Z037.datum017.exponent
    Elkies28.K28Z037.datum015.root Elkies28.K28Z037.datum016.root Elkies28.K28Z037.datum017.root
    84432 84433 84434
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum015 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum015 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum015 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum015 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum015 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84432, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum016 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨33, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum016 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum016 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum016 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum016 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84433, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum017 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum017 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum017 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum017 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum017 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84434, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147764) =
      [(84432, 2), (84433, 2), (84434, 2)])

/-- Fully split scalar CSR row 147765, above 1082989. -/
theorem row_147765 : ordinaryPi (FullData.A.row (147765 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1082989) := ⟨Elkies28.K28Z037.datum029.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147765 : Fin 149155) 1082989
    Elkies28.K28Z037.datum029.translatedRoot Elkies28.K28Z037.datum030.translatedRoot Elkies28.K28Z037.datum031.translatedRoot
    Elkies28.K28Z037.datum029.exponent Elkies28.K28Z037.datum030.exponent Elkies28.K28Z037.datum031.exponent
    Elkies28.K28Z037.datum029.root Elkies28.K28Z037.datum030.root Elkies28.K28Z037.datum031.root
    84446 84447 84448
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum029 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum029 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum029 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum029 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum029 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84446, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum030 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum030 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum030 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum030 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum030 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84447, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum031 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum031 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum031 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum031 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum031 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84448, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147765) =
      [(84446, 2), (84447, 2), (84448, 2)])

/-- Fully split scalar CSR row 147766, above 1083007. -/
theorem row_147766 : ordinaryPi (FullData.A.row (147766 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083007) := ⟨Elkies28.K28Z037.datum032.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147766 : Fin 149155) 1083007
    Elkies28.K28Z037.datum032.translatedRoot Elkies28.K28Z037.datum033.translatedRoot Elkies28.K28Z037.datum034.translatedRoot
    Elkies28.K28Z037.datum032.exponent Elkies28.K28Z037.datum033.exponent Elkies28.K28Z037.datum034.exponent
    Elkies28.K28Z037.datum032.root Elkies28.K28Z037.datum033.root Elkies28.K28Z037.datum034.root
    84449 84450 84451
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum032 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum032 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum032 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum032 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum032 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84449, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum033 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum033 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum033 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum033 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum033 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84450, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum034 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum034 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum034 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum034 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum034 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84451, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147766) =
      [(84449, 2), (84450, 2), (84451, 2)])

/-- Fully split scalar CSR row 147767, above 1083107. -/
theorem row_147767 : ordinaryPi (FullData.A.row (147767 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083107) := ⟨Elkies28.K28Z037.datum039.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147767 : Fin 149155) 1083107
    Elkies28.K28Z037.datum039.translatedRoot Elkies28.K28Z037.datum040.translatedRoot Elkies28.K28Z037.datum041.translatedRoot
    Elkies28.K28Z037.datum039.exponent Elkies28.K28Z037.datum040.exponent Elkies28.K28Z037.datum041.exponent
    Elkies28.K28Z037.datum039.root Elkies28.K28Z037.datum040.root Elkies28.K28Z037.datum041.root
    84456 84457 84458
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum039 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨56, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum039 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum039 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum039 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum039 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84456, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum040 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨57, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum040 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum040 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum040 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum040 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84457, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum041 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum041 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum041 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum041 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum041 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84458, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147767) =
      [(84456, 2), (84457, 2), (84458, 2)])

/-- Fully split scalar CSR row 147768, above 1083151. -/
theorem row_147768 : ordinaryPi (FullData.A.row (147768 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083151) := ⟨Elkies28.K28Z037.datum043.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147768 : Fin 149155) 1083151
    Elkies28.K28Z037.datum043.translatedRoot Elkies28.K28Z037.datum044.translatedRoot Elkies28.K28Z037.datum045.translatedRoot
    Elkies28.K28Z037.datum043.exponent Elkies28.K28Z037.datum044.exponent Elkies28.K28Z037.datum045.exponent
    Elkies28.K28Z037.datum043.root Elkies28.K28Z037.datum044.root Elkies28.K28Z037.datum045.root
    84460 84461 84462
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum043 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum043 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum043 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum043 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum043 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84460, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum044 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum044 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum044 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum044 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum044 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84461, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum045 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum045 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum045 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum045 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum045 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84462, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147768) =
      [(84460, 2), (84461, 2), (84462, 2)])

/-- Fully split scalar CSR row 147769, above 1083241. -/
theorem row_147769 : ordinaryPi (FullData.A.row (147769 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083241) := ⟨Elkies28.K28Z037.datum047.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147769 : Fin 149155) 1083241
    Elkies28.K28Z037.datum047.translatedRoot Elkies28.K28Z037.datum048.translatedRoot Elkies28.K28Z037.datum049.translatedRoot
    Elkies28.K28Z037.datum047.exponent Elkies28.K28Z037.datum048.exponent Elkies28.K28Z037.datum049.exponent
    Elkies28.K28Z037.datum047.root Elkies28.K28Z037.datum048.root Elkies28.K28Z037.datum049.root
    84464 84465 84466
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum047 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum047 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum047 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum047 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum047 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84464, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum048 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum048 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum048 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum048 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum048 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84465, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum049 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum049 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum049 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum049 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum049 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84466, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147769) =
      [(84464, 2), (84465, 2), (84466, 2)])

/-- Fully split scalar CSR row 147770, above 1083283. -/
theorem row_147770 : ordinaryPi (FullData.A.row (147770 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083283) := ⟨Elkies28.K28Z037.datum051.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147770 : Fin 149155) 1083283
    Elkies28.K28Z037.datum051.translatedRoot Elkies28.K28Z037.datum052.translatedRoot Elkies28.K28Z037.datum053.translatedRoot
    Elkies28.K28Z037.datum051.exponent Elkies28.K28Z037.datum052.exponent Elkies28.K28Z037.datum053.exponent
    Elkies28.K28Z037.datum051.root Elkies28.K28Z037.datum052.root Elkies28.K28Z037.datum053.root
    84468 84469 84470
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum051 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum051 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum051 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum051 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum051 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84468, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum052 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨69, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum052 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum052 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum052 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum052 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84469, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum053 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨70, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum053 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum053 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum053 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum053 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84470, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147770) =
      [(84468, 2), (84469, 2), (84470, 2)])

/-- Fully split scalar CSR row 147771, above 1083287. -/
theorem row_147771 : ordinaryPi (FullData.A.row (147771 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083287) := ⟨Elkies28.K28Z037.datum054.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147771 : Fin 149155) 1083287
    Elkies28.K28Z037.datum054.translatedRoot Elkies28.K28Z037.datum055.translatedRoot Elkies28.K28Z037.datum056.translatedRoot
    Elkies28.K28Z037.datum054.exponent Elkies28.K28Z037.datum055.exponent Elkies28.K28Z037.datum056.exponent
    Elkies28.K28Z037.datum054.root Elkies28.K28Z037.datum055.root Elkies28.K28Z037.datum056.root
    84471 84472 84473
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum054 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum054 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum054 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum054 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum054 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84471, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum055 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum055 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum055 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum055 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum055 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84472, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum056 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum056 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum056 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum056 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum056 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84473, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147771) =
      [(84471, 2), (84472, 2), (84473, 2)])

/-- Fully split scalar CSR row 147772, above 1083301. -/
theorem row_147772 : ordinaryPi (FullData.A.row (147772 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083301) := ⟨Elkies28.K28Z037.datum057.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147772 : Fin 149155) 1083301
    Elkies28.K28Z037.datum057.translatedRoot Elkies28.K28Z037.datum058.translatedRoot Elkies28.K28Z037.datum059.translatedRoot
    Elkies28.K28Z037.datum057.exponent Elkies28.K28Z037.datum058.exponent Elkies28.K28Z037.datum059.exponent
    Elkies28.K28Z037.datum057.root Elkies28.K28Z037.datum058.root Elkies28.K28Z037.datum059.root
    84474 84475 84476
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum057 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨74, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum057 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum057 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum057 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum057 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84474, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum058 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨75, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum058 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum058 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum058 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum058 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84475, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum059 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum059 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum059 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum059 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum059 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84476, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147772) =
      [(84474, 2), (84475, 2), (84476, 2)])

/-- Fully split scalar CSR row 147773, above 1083317. -/
theorem row_147773 : ordinaryPi (FullData.A.row (147773 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083317) := ⟨Elkies28.K28Z037.datum061.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147773 : Fin 149155) 1083317
    Elkies28.K28Z037.datum061.translatedRoot Elkies28.K28Z037.datum062.translatedRoot Elkies28.K28Z037.datum063.translatedRoot
    Elkies28.K28Z037.datum061.exponent Elkies28.K28Z037.datum062.exponent Elkies28.K28Z037.datum063.exponent
    Elkies28.K28Z037.datum061.root Elkies28.K28Z037.datum062.root Elkies28.K28Z037.datum063.root
    84478 84479 84480
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum061 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum061 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum061 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum061 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum061 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84478, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum062 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum062 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum062 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum062 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum062 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84479, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum063 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum063 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum063 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum063 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum063 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84480, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147773) =
      [(84478, 2), (84479, 2), (84480, 2)])

/-- Fully split scalar CSR row 147774, above 1083371. -/
theorem row_147774 : ordinaryPi (FullData.A.row (147774 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083371) := ⟨Elkies28.K28Z037.datum067.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147774 : Fin 149155) 1083371
    Elkies28.K28Z037.datum067.translatedRoot Elkies28.K28Z037.datum068.translatedRoot Elkies28.K28Z037.datum069.translatedRoot
    Elkies28.K28Z037.datum067.exponent Elkies28.K28Z037.datum068.exponent Elkies28.K28Z037.datum069.exponent
    Elkies28.K28Z037.datum067.root Elkies28.K28Z037.datum068.root Elkies28.K28Z037.datum069.root
    84484 84485 84486
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum067 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum067 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum067 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum067 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum067 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84484, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum068 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum068 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum068 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum068 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum068 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84485, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum069 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨86, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum069 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum069 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum069 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum069 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84486, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147774) =
      [(84484, 2), (84485, 2), (84486, 2)])

/-- Fully split scalar CSR row 147775, above 1083443. -/
theorem row_147775 : ordinaryPi (FullData.A.row (147775 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083443) := ⟨Elkies28.K28Z037.datum072.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147775 : Fin 149155) 1083443
    Elkies28.K28Z037.datum072.translatedRoot Elkies28.K28Z037.datum073.translatedRoot Elkies28.K28Z037.datum074.translatedRoot
    Elkies28.K28Z037.datum072.exponent Elkies28.K28Z037.datum073.exponent Elkies28.K28Z037.datum074.exponent
    Elkies28.K28Z037.datum072.root Elkies28.K28Z037.datum073.root Elkies28.K28Z037.datum074.root
    84489 84490 84491
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum072 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum072 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum072 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum072 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum072 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84489, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum073 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum073 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum073 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum073 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum073 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84490, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum074 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum074 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum074 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum074 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum074 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84491, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147775) =
      [(84489, 2), (84490, 2), (84491, 2)])

/-- Fully split scalar CSR row 147776, above 1083473. -/
theorem row_147776 : ordinaryPi (FullData.A.row (147776 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083473) := ⟨Elkies28.K28Z037.datum077.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147776 : Fin 149155) 1083473
    Elkies28.K28Z037.datum077.translatedRoot Elkies28.K28Z037.datum078.translatedRoot Elkies28.K28Z037.datum079.translatedRoot
    Elkies28.K28Z037.datum077.exponent Elkies28.K28Z037.datum078.exponent Elkies28.K28Z037.datum079.exponent
    Elkies28.K28Z037.datum077.root Elkies28.K28Z037.datum078.root Elkies28.K28Z037.datum079.root
    84494 84495 84496
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum077 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum077 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum077 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum077 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum077 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84494, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum078 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum078 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum078 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum078 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum078 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84495, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum079 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum079 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum079 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum079 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum079 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84496, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147776) =
      [(84494, 2), (84495, 2), (84496, 2)])

/-- Fully split scalar CSR row 147777, above 1083571. -/
theorem row_147777 : ordinaryPi (FullData.A.row (147777 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083571) := ⟨Elkies28.K28Z037.datum082.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147777 : Fin 149155) 1083571
    Elkies28.K28Z037.datum082.translatedRoot Elkies28.K28Z037.datum083.translatedRoot Elkies28.K28Z037.datum084.translatedRoot
    Elkies28.K28Z037.datum082.exponent Elkies28.K28Z037.datum083.exponent Elkies28.K28Z037.datum084.exponent
    Elkies28.K28Z037.datum082.root Elkies28.K28Z037.datum083.root Elkies28.K28Z037.datum084.root
    84499 84500 84501
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum082 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum082 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum082 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum082 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum082 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84499, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum083 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum083 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum083 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum083 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum083 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84500, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum084 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum084 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum084 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum084 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum084 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84501, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147777) =
      [(84499, 2), (84500, 2), (84501, 2)])

/-- Fully split scalar CSR row 147778, above 1083601. -/
theorem row_147778 : ordinaryPi (FullData.A.row (147778 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083601) := ⟨Elkies28.K28Z037.datum086.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147778 : Fin 149155) 1083601
    Elkies28.K28Z037.datum086.translatedRoot Elkies28.K28Z037.datum087.translatedRoot Elkies28.K28Z037.datum088.translatedRoot
    Elkies28.K28Z037.datum086.exponent Elkies28.K28Z037.datum087.exponent Elkies28.K28Z037.datum088.exponent
    Elkies28.K28Z037.datum086.root Elkies28.K28Z037.datum087.root Elkies28.K28Z037.datum088.root
    84503 84504 84505
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum086 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum086 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum086 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum086 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum086 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84503, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum087 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum087 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum087 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum087 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum087 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84504, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum088 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum088 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum088 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum088 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum088 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84505, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147778) =
      [(84503, 2), (84504, 2), (84505, 2)])

/-- Fully split scalar CSR row 147779, above 1083827. -/
theorem row_147779 : ordinaryPi (FullData.A.row (147779 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083827) := ⟨Elkies28.K28Z037.datum094.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147779 : Fin 149155) 1083827
    Elkies28.K28Z037.datum094.translatedRoot Elkies28.K28Z037.datum095.translatedRoot Elkies28.K28Z037.datum096.translatedRoot
    Elkies28.K28Z037.datum094.exponent Elkies28.K28Z037.datum095.exponent Elkies28.K28Z037.datum096.exponent
    Elkies28.K28Z037.datum094.root Elkies28.K28Z037.datum095.root Elkies28.K28Z037.datum096.root
    84511 84512 84513
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum094 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum094 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum094 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum094 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum094 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84511, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum095 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum095 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum095 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum095 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum095 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84512, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum096 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum096 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum096 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum096 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum096 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84513, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147779) =
      [(84511, 2), (84512, 2), (84513, 2)])

/-- Fully split scalar CSR row 147780, above 1083899. -/
theorem row_147780 : ordinaryPi (FullData.A.row (147780 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083899) := ⟨Elkies28.K28Z037.datum101.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147780 : Fin 149155) 1083899
    Elkies28.K28Z037.datum101.translatedRoot Elkies28.K28Z037.datum102.translatedRoot Elkies28.K28Z037.datum103.translatedRoot
    Elkies28.K28Z037.datum101.exponent Elkies28.K28Z037.datum102.exponent Elkies28.K28Z037.datum103.exponent
    Elkies28.K28Z037.datum101.root Elkies28.K28Z037.datum102.root Elkies28.K28Z037.datum103.root
    84518 84519 84520
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum101 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum101 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum101 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum101 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum101 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84518, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum102 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨119, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum102 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum102 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum102 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum102 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84519, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum103 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨120, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum103 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum103 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum103 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum103 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84520, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147780) =
      [(84518, 2), (84519, 2), (84520, 2)])

/-- Fully split scalar CSR row 147781, above 1083983. -/
theorem row_147781 : ordinaryPi (FullData.A.row (147781 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1083983) := ⟨Elkies28.K28Z037.datum108.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147781 : Fin 149155) 1083983
    Elkies28.K28Z037.datum108.translatedRoot Elkies28.K28Z037.datum109.translatedRoot Elkies28.K28Z037.datum110.translatedRoot
    Elkies28.K28Z037.datum108.exponent Elkies28.K28Z037.datum109.exponent Elkies28.K28Z037.datum110.exponent
    Elkies28.K28Z037.datum108.root Elkies28.K28Z037.datum109.root Elkies28.K28Z037.datum110.root
    84525 84526 84527
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum108 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum108 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum108 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum108 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum108 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84525, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum109 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum109 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum109 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum109 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum109 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84526, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum110 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum110 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum110 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum110 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum110 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84527, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147781) =
      [(84525, 2), (84526, 2), (84527, 2)])

/-- Fully split scalar CSR row 147782, above 1084157. -/
theorem row_147782 : ordinaryPi (FullData.A.row (147782 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084157) := ⟨Elkies28.K28Z037.datum119.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147782 : Fin 149155) 1084157
    Elkies28.K28Z037.datum119.translatedRoot Elkies28.K28Z037.datum120.translatedRoot Elkies28.K28Z037.datum121.translatedRoot
    Elkies28.K28Z037.datum119.exponent Elkies28.K28Z037.datum120.exponent Elkies28.K28Z037.datum121.exponent
    Elkies28.K28Z037.datum119.root Elkies28.K28Z037.datum120.root Elkies28.K28Z037.datum121.root
    84536 84537 84538
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum119 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨136, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum119 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum119 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum119 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum119 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84536, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum120 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum120 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum120 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum120 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum120 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84537, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum121 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum121 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum121 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum121 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum121 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84538, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147782) =
      [(84536, 2), (84537, 2), (84538, 2)])

/-- Fully split scalar CSR row 147783, above 1084267. -/
theorem row_147783 : ordinaryPi (FullData.A.row (147783 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084267) := ⟨Elkies28.K28Z037.datum127.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147783 : Fin 149155) 1084267
    Elkies28.K28Z037.datum127.translatedRoot Elkies28.K28Z037.datum128.translatedRoot Elkies28.K28Z037.datum129.translatedRoot
    Elkies28.K28Z037.datum127.exponent Elkies28.K28Z037.datum128.exponent Elkies28.K28Z037.datum129.exponent
    Elkies28.K28Z037.datum127.root Elkies28.K28Z037.datum128.root Elkies28.K28Z037.datum129.root
    84544 84545 84546
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum127 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨144, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum127 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum127 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum127 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum127 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84544, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum128 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨145, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum128 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum128 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum128 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum128 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84545, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum129 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨146, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum129 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum129 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum129 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum129 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84546, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147783) =
      [(84544, 2), (84545, 2), (84546, 2)])

/-- Fully split scalar CSR row 147784, above 1084297. -/
theorem row_147784 : ordinaryPi (FullData.A.row (147784 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084297) := ⟨Elkies28.K28Z037.datum130.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147784 : Fin 149155) 1084297
    Elkies28.K28Z037.datum130.translatedRoot Elkies28.K28Z037.datum131.translatedRoot Elkies28.K28Z037.datum132.translatedRoot
    Elkies28.K28Z037.datum130.exponent Elkies28.K28Z037.datum131.exponent Elkies28.K28Z037.datum132.exponent
    Elkies28.K28Z037.datum130.root Elkies28.K28Z037.datum131.root Elkies28.K28Z037.datum132.root
    84547 84548 84549
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum130 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum130 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum130 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum130 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum130 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84547, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum131 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum131 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum131 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum131 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum131 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84548, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum132 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum132 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum132 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum132 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum132 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84549, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147784) =
      [(84547, 2), (84548, 2), (84549, 2)])

/-- Fully split scalar CSR row 147785, above 1084373. -/
theorem row_147785 : ordinaryPi (FullData.A.row (147785 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084373) := ⟨Elkies28.K28Z037.datum135.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147785 : Fin 149155) 1084373
    Elkies28.K28Z037.datum135.translatedRoot Elkies28.K28Z037.datum136.translatedRoot Elkies28.K28Z037.datum137.translatedRoot
    Elkies28.K28Z037.datum135.exponent Elkies28.K28Z037.datum136.exponent Elkies28.K28Z037.datum137.exponent
    Elkies28.K28Z037.datum135.root Elkies28.K28Z037.datum136.root Elkies28.K28Z037.datum137.root
    84552 84553 84554
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum135 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨152, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum135 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum135 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum135 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum135 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84552, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum136 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum136 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum136 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum136 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum136 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84553, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum137 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum137 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum137 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum137 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum137 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84554, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147785) =
      [(84552, 2), (84553, 2), (84554, 2)])

/-- Fully split scalar CSR row 147786, above 1084403. -/
theorem row_147786 : ordinaryPi (FullData.A.row (147786 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084403) := ⟨Elkies28.K28Z037.datum138.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147786 : Fin 149155) 1084403
    Elkies28.K28Z037.datum138.translatedRoot Elkies28.K28Z037.datum139.translatedRoot Elkies28.K28Z037.datum140.translatedRoot
    Elkies28.K28Z037.datum138.exponent Elkies28.K28Z037.datum139.exponent Elkies28.K28Z037.datum140.exponent
    Elkies28.K28Z037.datum138.root Elkies28.K28Z037.datum139.root Elkies28.K28Z037.datum140.root
    84555 84556 84557
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum138 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum138 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum138 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum138 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum138 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84555, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum139 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨156, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum139 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum139 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum139 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum139 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84556, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum140 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨157, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum140 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum140 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum140 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum140 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84557, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147786) =
      [(84555, 2), (84556, 2), (84557, 2)])

/-- Fully split scalar CSR row 147787, above 1084423. -/
theorem row_147787 : ordinaryPi (FullData.A.row (147787 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084423) := ⟨Elkies28.K28Z037.datum141.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147787 : Fin 149155) 1084423
    Elkies28.K28Z037.datum141.translatedRoot Elkies28.K28Z037.datum142.translatedRoot Elkies28.K28Z037.datum143.translatedRoot
    Elkies28.K28Z037.datum141.exponent Elkies28.K28Z037.datum142.exponent Elkies28.K28Z037.datum143.exponent
    Elkies28.K28Z037.datum141.root Elkies28.K28Z037.datum142.root Elkies28.K28Z037.datum143.root
    84558 84559 84560
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum141 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨158, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum141 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum141 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum141 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum141 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84558, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum142 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨159, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum142 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum142 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum142 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum142 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84559, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum143 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨160, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum143 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum143 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum143 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum143 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84560, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147787) =
      [(84558, 2), (84559, 2), (84560, 2)])

/-- Fully split scalar CSR row 147788, above 1084451. -/
theorem row_147788 : ordinaryPi (FullData.A.row (147788 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084451) := ⟨Elkies28.K28Z037.datum145.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147788 : Fin 149155) 1084451
    Elkies28.K28Z037.datum145.translatedRoot Elkies28.K28Z037.datum146.translatedRoot Elkies28.K28Z037.datum147.translatedRoot
    Elkies28.K28Z037.datum145.exponent Elkies28.K28Z037.datum146.exponent Elkies28.K28Z037.datum147.exponent
    Elkies28.K28Z037.datum145.root Elkies28.K28Z037.datum146.root Elkies28.K28Z037.datum147.root
    84562 84563 84564
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum145 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum145 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum145 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum145 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum145 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84562, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum146 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum146 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum146 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum146 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum146 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84563, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum147 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum147 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum147 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum147 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum147 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84564, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147788) =
      [(84562, 2), (84563, 2), (84564, 2)])

/-- Fully split scalar CSR row 147789, above 1084471. -/
theorem row_147789 : ordinaryPi (FullData.A.row (147789 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084471) := ⟨Elkies28.K28Z037.datum149.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147789 : Fin 149155) 1084471
    Elkies28.K28Z037.datum149.translatedRoot Elkies28.K28Z037.datum150.translatedRoot Elkies28.K28Z037.datum151.translatedRoot
    Elkies28.K28Z037.datum149.exponent Elkies28.K28Z037.datum150.exponent Elkies28.K28Z037.datum151.exponent
    Elkies28.K28Z037.datum149.root Elkies28.K28Z037.datum150.root Elkies28.K28Z037.datum151.root
    84566 84567 84568
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum149 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum149 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum149 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum149 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum149 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84566, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum150 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum150 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum150 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum150 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum150 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84567, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum151 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨168, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum151 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum151 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum151 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum151 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84568, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147789) =
      [(84566, 2), (84567, 2), (84568, 2)])

/-- Fully split scalar CSR row 147790, above 1084477. -/
theorem row_147790 : ordinaryPi (FullData.A.row (147790 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084477) := ⟨Elkies28.K28Z037.datum152.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147790 : Fin 149155) 1084477
    Elkies28.K28Z037.datum152.translatedRoot Elkies28.K28Z037.datum153.translatedRoot Elkies28.K28Z037.datum154.translatedRoot
    Elkies28.K28Z037.datum152.exponent Elkies28.K28Z037.datum153.exponent Elkies28.K28Z037.datum154.exponent
    Elkies28.K28Z037.datum152.root Elkies28.K28Z037.datum153.root Elkies28.K28Z037.datum154.root
    84569 84570 84571
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum152 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨169, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum152 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum152 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum152 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum152 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84569, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum153 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨170, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum153 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum153 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum153 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum153 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84570, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum154 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨171, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum154 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum154 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum154 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum154 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84571, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147790) =
      [(84569, 2), (84570, 2), (84571, 2)])

/-- Fully split scalar CSR row 147791, above 1084613. -/
theorem row_147791 : ordinaryPi (FullData.A.row (147791 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084613) := ⟨Elkies28.K28Z037.datum160.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147791 : Fin 149155) 1084613
    Elkies28.K28Z037.datum160.translatedRoot Elkies28.K28Z037.datum161.translatedRoot Elkies28.K28Z037.datum162.translatedRoot
    Elkies28.K28Z037.datum160.exponent Elkies28.K28Z037.datum161.exponent Elkies28.K28Z037.datum162.exponent
    Elkies28.K28Z037.datum160.root Elkies28.K28Z037.datum161.root Elkies28.K28Z037.datum162.root
    84577 84578 84579
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum160 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨177, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum160 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum160 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum160 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum160 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84577, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum161 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨178, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum161 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum161 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum161 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum161 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84578, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum162 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨179, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum162 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum162 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum162 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum162 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84579, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147791) =
      [(84577, 2), (84578, 2), (84579, 2)])

/-- Fully split scalar CSR row 147792, above 1084621. -/
theorem row_147792 : ordinaryPi (FullData.A.row (147792 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084621) := ⟨Elkies28.K28Z037.datum163.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147792 : Fin 149155) 1084621
    Elkies28.K28Z037.datum163.translatedRoot Elkies28.K28Z037.datum164.translatedRoot Elkies28.K28Z037.datum165.translatedRoot
    Elkies28.K28Z037.datum163.exponent Elkies28.K28Z037.datum164.exponent Elkies28.K28Z037.datum165.exponent
    Elkies28.K28Z037.datum163.root Elkies28.K28Z037.datum164.root Elkies28.K28Z037.datum165.root
    84580 84581 84582
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum163 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum163 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum163 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum163 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum163 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84580, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum164 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum164 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum164 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum164 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum164 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84581, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum165 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum165 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum165 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum165 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum165 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84582, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147792) =
      [(84580, 2), (84581, 2), (84582, 2)])

/-- Fully split scalar CSR row 147793, above 1084711. -/
theorem row_147793 : ordinaryPi (FullData.A.row (147793 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084711) := ⟨Elkies28.K28Z037.datum170.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147793 : Fin 149155) 1084711
    Elkies28.K28Z037.datum170.translatedRoot Elkies28.K28Z037.datum171.translatedRoot Elkies28.K28Z037.datum172.translatedRoot
    Elkies28.K28Z037.datum170.exponent Elkies28.K28Z037.datum171.exponent Elkies28.K28Z037.datum172.exponent
    Elkies28.K28Z037.datum170.root Elkies28.K28Z037.datum171.root Elkies28.K28Z037.datum172.root
    84587 84588 84589
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum170 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨187, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum170 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum170 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum170 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum170 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84587, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum171 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨188, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum171 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum171 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum171 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum171 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84588, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum172 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨189, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum172 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum172 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum172 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum172 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84589, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147793) =
      [(84587, 2), (84588, 2), (84589, 2)])

/-- Fully split scalar CSR row 147794, above 1084771. -/
theorem row_147794 : ordinaryPi (FullData.A.row (147794 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084771) := ⟨Elkies28.K28Z037.datum174.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147794 : Fin 149155) 1084771
    Elkies28.K28Z037.datum174.translatedRoot Elkies28.K28Z037.datum175.translatedRoot Elkies28.K28Z037.datum176.translatedRoot
    Elkies28.K28Z037.datum174.exponent Elkies28.K28Z037.datum175.exponent Elkies28.K28Z037.datum176.exponent
    Elkies28.K28Z037.datum174.root Elkies28.K28Z037.datum175.root Elkies28.K28Z037.datum176.root
    84591 84592 84593
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum174 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum174 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum174 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum174 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum174 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84591, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum175 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum175 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum175 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum175 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum175 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84592, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum176 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum176 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum176 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum176 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum176 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84593, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147794) =
      [(84591, 2), (84592, 2), (84593, 2)])

/-- Fully split scalar CSR row 147795, above 1084829. -/
theorem row_147795 : ordinaryPi (FullData.A.row (147795 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084829) := ⟨Elkies28.K28Z037.datum180.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147795 : Fin 149155) 1084829
    Elkies28.K28Z037.datum180.translatedRoot Elkies28.K28Z037.datum181.translatedRoot Elkies28.K28Z037.datum182.translatedRoot
    Elkies28.K28Z037.datum180.exponent Elkies28.K28Z037.datum181.exponent Elkies28.K28Z037.datum182.exponent
    Elkies28.K28Z037.datum180.root Elkies28.K28Z037.datum181.root Elkies28.K28Z037.datum182.root
    84597 84598 84599
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum180 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨197, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum180 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum180 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum180 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum180 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84597, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum181 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨198, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum181 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum181 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum181 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum181 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84598, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum182 ∈ Elkies28.K28C422.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨199, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum182 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hc))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum182 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum182 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum182 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84599, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147795) =
      [(84597, 2), (84598, 2), (84599, 2)])

/-- Fully split scalar CSR row 147796, above 1084943. -/
theorem row_147796 : ordinaryPi (FullData.A.row (147796 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084943) := ⟨Elkies28.K28Z037.datum187.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147796 : Fin 149155) 1084943
    Elkies28.K28Z037.datum187.translatedRoot Elkies28.K28Z037.datum188.translatedRoot Elkies28.K28Z037.datum189.translatedRoot
    Elkies28.K28Z037.datum187.exponent Elkies28.K28Z037.datum188.exponent Elkies28.K28Z037.datum189.exponent
    Elkies28.K28Z037.datum187.root Elkies28.K28Z037.datum188.root Elkies28.K28Z037.datum189.root
    84604 84605 84606
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum187 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨4, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum187 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum187 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum187 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum187 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84604, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum188 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨5, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum188 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum188 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum188 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum188 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84605, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum189 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨6, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum189 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum189 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum189 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum189 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84606, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147796) =
      [(84604, 2), (84605, 2), (84606, 2)])

/-- Fully split scalar CSR row 147797, above 1084981. -/
theorem row_147797 : ordinaryPi (FullData.A.row (147797 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1084981) := ⟨Elkies28.K28Z037.datum191.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147797 : Fin 149155) 1084981
    Elkies28.K28Z037.datum191.translatedRoot Elkies28.K28Z037.datum192.translatedRoot Elkies28.K28Z037.datum193.translatedRoot
    Elkies28.K28Z037.datum191.exponent Elkies28.K28Z037.datum192.exponent Elkies28.K28Z037.datum193.exponent
    Elkies28.K28Z037.datum191.root Elkies28.K28Z037.datum192.root Elkies28.K28Z037.datum193.root
    84608 84609 84610
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum191 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨8, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum191 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum191 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum191 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum191 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84608, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum192 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨9, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum192 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum192 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum192 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum192 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84609, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum193 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨10, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum193 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum193 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum193 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum193 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84610, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147797) =
      [(84608, 2), (84609, 2), (84610, 2)])

/-- Fully split scalar CSR row 147798, above 1085141. -/
theorem row_147798 : ordinaryPi (FullData.A.row (147798 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085141) := ⟨Elkies28.K28Z037.datum204.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147798 : Fin 149155) 1085141
    Elkies28.K28Z037.datum204.translatedRoot Elkies28.K28Z037.datum205.translatedRoot Elkies28.K28Z037.datum206.translatedRoot
    Elkies28.K28Z037.datum204.exponent Elkies28.K28Z037.datum205.exponent Elkies28.K28Z037.datum206.exponent
    Elkies28.K28Z037.datum204.root Elkies28.K28Z037.datum205.root Elkies28.K28Z037.datum206.root
    84621 84622 84623
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum204 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum204 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum204 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum204 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum204 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84621, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum205 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum205 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum205 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum205 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum205 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84622, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum206 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum206 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum206 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum206 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum206 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84623, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147798) =
      [(84621, 2), (84622, 2), (84623, 2)])

/-- Fully split scalar CSR row 147799, above 1085269. -/
theorem row_147799 : ordinaryPi (FullData.A.row (147799 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085269) := ⟨Elkies28.K28Z037.datum210.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147799 : Fin 149155) 1085269
    Elkies28.K28Z037.datum210.translatedRoot Elkies28.K28Z037.datum211.translatedRoot Elkies28.K28Z037.datum212.translatedRoot
    Elkies28.K28Z037.datum210.exponent Elkies28.K28Z037.datum211.exponent Elkies28.K28Z037.datum212.exponent
    Elkies28.K28Z037.datum210.root Elkies28.K28Z037.datum211.root Elkies28.K28Z037.datum212.root
    84627 84628 84629
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum210 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum210 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum210 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum210 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum210 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84627, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum211 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum211 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum211 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum211 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum211 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84628, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum212 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum212 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum212 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum212 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum212 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84629, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147799) =
      [(84627, 2), (84628, 2), (84629, 2)])

/-- Fully split scalar CSR row 147800, above 1085353. -/
theorem row_147800 : ordinaryPi (FullData.A.row (147800 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085353) := ⟨Elkies28.K28Z037.datum213.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147800 : Fin 149155) 1085353
    Elkies28.K28Z037.datum213.translatedRoot Elkies28.K28Z037.datum214.translatedRoot Elkies28.K28Z037.datum215.translatedRoot
    Elkies28.K28Z037.datum213.exponent Elkies28.K28Z037.datum214.exponent Elkies28.K28Z037.datum215.exponent
    Elkies28.K28Z037.datum213.root Elkies28.K28Z037.datum214.root Elkies28.K28Z037.datum215.root
    84630 84631 84632
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum213 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨30, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum213 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum213 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum213 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum213 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84630, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum214 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨31, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum214 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum214 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum214 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum214 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84631, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum215 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨32, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum215 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum215 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum215 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum215 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84632, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147800) =
      [(84630, 2), (84631, 2), (84632, 2)])

/-- Fully split scalar CSR row 147801, above 1085389. -/
theorem row_147801 : ordinaryPi (FullData.A.row (147801 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085389) := ⟨Elkies28.K28Z037.datum217.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147801 : Fin 149155) 1085389
    Elkies28.K28Z037.datum217.translatedRoot Elkies28.K28Z037.datum218.translatedRoot Elkies28.K28Z037.datum219.translatedRoot
    Elkies28.K28Z037.datum217.exponent Elkies28.K28Z037.datum218.exponent Elkies28.K28Z037.datum219.exponent
    Elkies28.K28Z037.datum217.root Elkies28.K28Z037.datum218.root Elkies28.K28Z037.datum219.root
    84634 84635 84636
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum217 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum217 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum217 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum217 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum217 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84634, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum218 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum218 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum218 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum218 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum218 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84635, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum219 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum219 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum219 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum219 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum219 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84636, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147801) =
      [(84634, 2), (84635, 2), (84636, 2)])

/-- Fully split scalar CSR row 147802, above 1085429. -/
theorem row_147802 : ordinaryPi (FullData.A.row (147802 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085429) := ⟨Elkies28.K28Z037.datum221.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147802 : Fin 149155) 1085429
    Elkies28.K28Z037.datum221.translatedRoot Elkies28.K28Z037.datum222.translatedRoot Elkies28.K28Z037.datum223.translatedRoot
    Elkies28.K28Z037.datum221.exponent Elkies28.K28Z037.datum222.exponent Elkies28.K28Z037.datum223.exponent
    Elkies28.K28Z037.datum221.root Elkies28.K28Z037.datum222.root Elkies28.K28Z037.datum223.root
    84638 84639 84640
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum221 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨38, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum221 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum221 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum221 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum221 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84638, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum222 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨39, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum222 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum222 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum222 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum222 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84639, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum223 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨40, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum223 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum223 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum223 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum223 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84640, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147802) =
      [(84638, 2), (84639, 2), (84640, 2)])

/-- Fully split scalar CSR row 147803, above 1085587. -/
theorem row_147803 : ordinaryPi (FullData.A.row (147803 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085587) := ⟨Elkies28.K28Z037.datum229.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147803 : Fin 149155) 1085587
    Elkies28.K28Z037.datum229.translatedRoot Elkies28.K28Z037.datum230.translatedRoot Elkies28.K28Z037.datum231.translatedRoot
    Elkies28.K28Z037.datum229.exponent Elkies28.K28Z037.datum230.exponent Elkies28.K28Z037.datum231.exponent
    Elkies28.K28Z037.datum229.root Elkies28.K28Z037.datum230.root Elkies28.K28Z037.datum231.root
    84646 84647 84648
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum229 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum229 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum229 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum229 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum229 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84646, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum230 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum230 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum230 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum230 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum230 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84647, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum231 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨48, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum231 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum231 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum231 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum231 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84648, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147803) =
      [(84646, 2), (84647, 2), (84648, 2)])

/-- Fully split scalar CSR row 147804, above 1085663. -/
theorem row_147804 : ordinaryPi (FullData.A.row (147804 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085663) := ⟨Elkies28.K28Z037.datum235.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147804 : Fin 149155) 1085663
    Elkies28.K28Z037.datum235.translatedRoot Elkies28.K28Z037.datum236.translatedRoot Elkies28.K28Z037.datum237.translatedRoot
    Elkies28.K28Z037.datum235.exponent Elkies28.K28Z037.datum236.exponent Elkies28.K28Z037.datum237.exponent
    Elkies28.K28Z037.datum235.root Elkies28.K28Z037.datum236.root Elkies28.K28Z037.datum237.root
    84652 84653 84654
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum235 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨52, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum235 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum235 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum235 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum235 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84652, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum236 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨53, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum236 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum236 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum236 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum236 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84653, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum237 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨54, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum237 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum237 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum237 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum237 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84654, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147804) =
      [(84652, 2), (84653, 2), (84654, 2)])

/-- Fully split scalar CSR row 147805, above 1085767. -/
theorem row_147805 : ordinaryPi (FullData.A.row (147805 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085767) := ⟨Elkies28.K28Z037.datum243.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147805 : Fin 149155) 1085767
    Elkies28.K28Z037.datum243.translatedRoot Elkies28.K28Z037.datum244.translatedRoot Elkies28.K28Z037.datum245.translatedRoot
    Elkies28.K28Z037.datum243.exponent Elkies28.K28Z037.datum244.exponent Elkies28.K28Z037.datum245.exponent
    Elkies28.K28Z037.datum243.root Elkies28.K28Z037.datum244.root Elkies28.K28Z037.datum245.root
    84660 84661 84662
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum243 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum243 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum243 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum243 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum243 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84660, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum244 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum244 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum244 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum244 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum244 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84661, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum245 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum245 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum245 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum245 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum245 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84662, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147805) =
      [(84660, 2), (84661, 2), (84662, 2)])

/-- Fully split scalar CSR row 147806, above 1085779. -/
theorem row_147806 : ordinaryPi (FullData.A.row (147806 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085779) := ⟨Elkies28.K28Z037.datum247.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147806 : Fin 149155) 1085779
    Elkies28.K28Z037.datum247.translatedRoot Elkies28.K28Z037.datum248.translatedRoot Elkies28.K28Z037.datum249.translatedRoot
    Elkies28.K28Z037.datum247.exponent Elkies28.K28Z037.datum248.exponent Elkies28.K28Z037.datum249.exponent
    Elkies28.K28Z037.datum247.root Elkies28.K28Z037.datum248.root Elkies28.K28Z037.datum249.root
    84664 84665 84666
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum247 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨64, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum247 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum247 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum247 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum247 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84664, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum248 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨65, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum248 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum248 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum248 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum248 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84665, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum249 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum249 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum249 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum249 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum249 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84666, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147806) =
      [(84664, 2), (84665, 2), (84666, 2)])

/-- Fully split scalar CSR row 147807, above 1085971. -/
theorem row_147807 : ordinaryPi (FullData.A.row (147807 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1085971) := ⟨Elkies28.K28Z037.datum259.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147807 : Fin 149155) 1085971
    Elkies28.K28Z037.datum259.translatedRoot Elkies28.K28Z037.datum260.translatedRoot Elkies28.K28Z037.datum261.translatedRoot
    Elkies28.K28Z037.datum259.exponent Elkies28.K28Z037.datum260.exponent Elkies28.K28Z037.datum261.exponent
    Elkies28.K28Z037.datum259.root Elkies28.K28Z037.datum260.root Elkies28.K28Z037.datum261.root
    84676 84677 84678
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum259 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨76, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum259 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum259 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum259 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum259 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84676, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum260 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨77, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum260 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum260 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum260 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum260 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84677, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum261 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum261 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum261 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum261 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum261 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84678, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147807) =
      [(84676, 2), (84677, 2), (84678, 2)])

/-- Fully split scalar CSR row 147808, above 1086031. -/
theorem row_147808 : ordinaryPi (FullData.A.row (147808 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086031) := ⟨Elkies28.K28Z037.datum263.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147808 : Fin 149155) 1086031
    Elkies28.K28Z037.datum263.translatedRoot Elkies28.K28Z037.datum264.translatedRoot Elkies28.K28Z037.datum265.translatedRoot
    Elkies28.K28Z037.datum263.exponent Elkies28.K28Z037.datum264.exponent Elkies28.K28Z037.datum265.exponent
    Elkies28.K28Z037.datum263.root Elkies28.K28Z037.datum264.root Elkies28.K28Z037.datum265.root
    84680 84681 84682
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum263 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum263 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum263 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum263 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum263 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84680, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum264 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨81, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum264 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum264 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum264 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum264 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84681, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum265 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum265 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum265 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum265 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum265 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84682, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147808) =
      [(84680, 2), (84681, 2), (84682, 2)])

/-- Fully split scalar CSR row 147809, above 1086047. -/
theorem row_147809 : ordinaryPi (FullData.A.row (147809 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086047) := ⟨Elkies28.K28Z037.datum266.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147809 : Fin 149155) 1086047
    Elkies28.K28Z037.datum266.translatedRoot Elkies28.K28Z037.datum267.translatedRoot Elkies28.K28Z037.datum268.translatedRoot
    Elkies28.K28Z037.datum266.exponent Elkies28.K28Z037.datum267.exponent Elkies28.K28Z037.datum268.exponent
    Elkies28.K28Z037.datum266.root Elkies28.K28Z037.datum267.root Elkies28.K28Z037.datum268.root
    84683 84684 84685
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum266 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum266 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum266 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum266 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum266 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84683, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum267 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum267 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum267 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum267 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum267 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84684, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum268 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨85, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum268 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum268 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum268 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum268 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84685, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147809) =
      [(84683, 2), (84684, 2), (84685, 2)])

/-- Fully split scalar CSR row 147810, above 1086203. -/
theorem row_147810 : ordinaryPi (FullData.A.row (147810 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086203) := ⟨Elkies28.K28Z037.datum279.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147810 : Fin 149155) 1086203
    Elkies28.K28Z037.datum279.translatedRoot Elkies28.K28Z037.datum280.translatedRoot Elkies28.K28Z037.datum281.translatedRoot
    Elkies28.K28Z037.datum279.exponent Elkies28.K28Z037.datum280.exponent Elkies28.K28Z037.datum281.exponent
    Elkies28.K28Z037.datum279.root Elkies28.K28Z037.datum280.root Elkies28.K28Z037.datum281.root
    84696 84697 84698
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum279 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum279 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum279 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum279 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum279 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84696, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum280 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum280 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum280 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum280 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum280 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84697, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum281 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum281 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum281 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum281 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum281 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84698, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147810) =
      [(84696, 2), (84697, 2), (84698, 2)])

/-- Fully split scalar CSR row 147811, above 1086257. -/
theorem row_147811 : ordinaryPi (FullData.A.row (147811 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086257) := ⟨Elkies28.K28Z037.datum283.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147811 : Fin 149155) 1086257
    Elkies28.K28Z037.datum283.translatedRoot Elkies28.K28Z037.datum284.translatedRoot Elkies28.K28Z037.datum285.translatedRoot
    Elkies28.K28Z037.datum283.exponent Elkies28.K28Z037.datum284.exponent Elkies28.K28Z037.datum285.exponent
    Elkies28.K28Z037.datum283.root Elkies28.K28Z037.datum284.root Elkies28.K28Z037.datum285.root
    84700 84701 84702
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum283 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨100, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum283 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum283 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum283 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum283 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84700, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum284 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨101, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum284 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum284 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum284 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum284 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84701, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum285 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨102, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum285 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum285 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum285 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum285 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84702, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147811) =
      [(84700, 2), (84701, 2), (84702, 2)])

/-- Fully split scalar CSR row 147812, above 1086353. -/
theorem row_147812 : ordinaryPi (FullData.A.row (147812 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086353) := ⟨Elkies28.K28Z037.datum291.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147812 : Fin 149155) 1086353
    Elkies28.K28Z037.datum291.translatedRoot Elkies28.K28Z037.datum292.translatedRoot Elkies28.K28Z037.datum293.translatedRoot
    Elkies28.K28Z037.datum291.exponent Elkies28.K28Z037.datum292.exponent Elkies28.K28Z037.datum293.exponent
    Elkies28.K28Z037.datum291.root Elkies28.K28Z037.datum292.root Elkies28.K28Z037.datum293.root
    84708 84709 84710
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum291 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨108, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum291 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum291 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum291 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum291 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84708, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum292 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨109, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum292 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum292 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum292 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum292 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84709, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum293 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨110, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum293 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum293 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum293 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum293 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84710, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147812) =
      [(84708, 2), (84709, 2), (84710, 2)])

/-- Fully split scalar CSR row 147813, above 1086361. -/
theorem row_147813 : ordinaryPi (FullData.A.row (147813 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086361) := ⟨Elkies28.K28Z037.datum294.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147813 : Fin 149155) 1086361
    Elkies28.K28Z037.datum294.translatedRoot Elkies28.K28Z037.datum295.translatedRoot Elkies28.K28Z037.datum296.translatedRoot
    Elkies28.K28Z037.datum294.exponent Elkies28.K28Z037.datum295.exponent Elkies28.K28Z037.datum296.exponent
    Elkies28.K28Z037.datum294.root Elkies28.K28Z037.datum295.root Elkies28.K28Z037.datum296.root
    84711 84712 84713
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum294 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨111, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum294 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum294 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum294 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum294 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84711, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum295 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨112, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum295 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum295 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum295 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum295 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84712, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum296 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨113, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum296 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum296 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum296 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum296 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84713, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147813) =
      [(84711, 2), (84712, 2), (84713, 2)])

/-- Fully split scalar CSR row 147814, above 1086433. -/
theorem row_147814 : ordinaryPi (FullData.A.row (147814 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086433) := ⟨Elkies28.K28Z037.datum299.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147814 : Fin 149155) 1086433
    Elkies28.K28Z037.datum299.translatedRoot Elkies28.K28Z037.datum300.translatedRoot Elkies28.K28Z037.datum301.translatedRoot
    Elkies28.K28Z037.datum299.exponent Elkies28.K28Z037.datum300.exponent Elkies28.K28Z037.datum301.exponent
    Elkies28.K28Z037.datum299.root Elkies28.K28Z037.datum300.root Elkies28.K28Z037.datum301.root
    84716 84717 84718
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum299 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨116, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum299 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum299 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum299 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum299 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84716, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum300 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨117, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum300 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum300 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum300 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum300 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84717, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum301 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨118, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum301 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum301 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum301 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum301 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84718, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147814) =
      [(84716, 2), (84717, 2), (84718, 2)])

/-- Fully split scalar CSR row 147815, above 1086509. -/
theorem row_147815 : ordinaryPi (FullData.A.row (147815 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086509) := ⟨Elkies28.K28Z037.datum305.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147815 : Fin 149155) 1086509
    Elkies28.K28Z037.datum305.translatedRoot Elkies28.K28Z037.datum306.translatedRoot Elkies28.K28Z037.datum307.translatedRoot
    Elkies28.K28Z037.datum305.exponent Elkies28.K28Z037.datum306.exponent Elkies28.K28Z037.datum307.exponent
    Elkies28.K28Z037.datum305.root Elkies28.K28Z037.datum306.root Elkies28.K28Z037.datum307.root
    84722 84723 84724
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum305 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨122, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum305 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum305 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum305 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum305 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84722, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum306 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨123, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum306 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum306 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum306 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum306 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84723, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum307 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨124, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum307 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum307 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum307 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum307 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84724, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147815) =
      [(84722, 2), (84723, 2), (84724, 2)])

/-- Fully split scalar CSR row 147816, above 1086511. -/
theorem row_147816 : ordinaryPi (FullData.A.row (147816 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086511) := ⟨Elkies28.K28Z037.datum308.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147816 : Fin 149155) 1086511
    Elkies28.K28Z037.datum308.translatedRoot Elkies28.K28Z037.datum309.translatedRoot Elkies28.K28Z037.datum310.translatedRoot
    Elkies28.K28Z037.datum308.exponent Elkies28.K28Z037.datum309.exponent Elkies28.K28Z037.datum310.exponent
    Elkies28.K28Z037.datum308.root Elkies28.K28Z037.datum309.root Elkies28.K28Z037.datum310.root
    84725 84726 84727
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum308 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨125, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum308 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum308 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum308 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum308 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84725, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum309 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨126, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum309 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum309 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum309 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum309 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84726, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum310 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨127, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum310 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum310 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum310 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum310 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84727, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147816) =
      [(84725, 2), (84726, 2), (84727, 2)])

/-- Fully split scalar CSR row 147817, above 1086523. -/
theorem row_147817 : ordinaryPi (FullData.A.row (147817 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086523) := ⟨Elkies28.K28Z037.datum311.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147817 : Fin 149155) 1086523
    Elkies28.K28Z037.datum311.translatedRoot Elkies28.K28Z037.datum312.translatedRoot Elkies28.K28Z037.datum313.translatedRoot
    Elkies28.K28Z037.datum311.exponent Elkies28.K28Z037.datum312.exponent Elkies28.K28Z037.datum313.exponent
    Elkies28.K28Z037.datum311.root Elkies28.K28Z037.datum312.root Elkies28.K28Z037.datum313.root
    84728 84729 84730
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum311 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨128, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum311 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum311 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum311 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum311 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84728, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum312 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨129, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum312 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum312 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum312 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum312 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84729, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum313 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨130, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum313 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum313 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum313 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum313 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84730, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147817) =
      [(84728, 2), (84729, 2), (84730, 2)])

/-- Fully split scalar CSR row 147818, above 1086529. -/
theorem row_147818 : ordinaryPi (FullData.A.row (147818 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086529) := ⟨Elkies28.K28Z037.datum314.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147818 : Fin 149155) 1086529
    Elkies28.K28Z037.datum314.translatedRoot Elkies28.K28Z037.datum315.translatedRoot Elkies28.K28Z037.datum316.translatedRoot
    Elkies28.K28Z037.datum314.exponent Elkies28.K28Z037.datum315.exponent Elkies28.K28Z037.datum316.exponent
    Elkies28.K28Z037.datum314.root Elkies28.K28Z037.datum315.root Elkies28.K28Z037.datum316.root
    84731 84732 84733
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum314 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨131, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum314 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum314 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum314 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum314 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84731, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum315 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨132, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum315 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum315 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum315 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum315 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84732, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum316 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨133, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum316 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum316 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum316 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum316 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84733, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147818) =
      [(84731, 2), (84732, 2), (84733, 2)])

/-- Fully split scalar CSR row 147819, above 1086607. -/
theorem row_147819 : ordinaryPi (FullData.A.row (147819 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086607) := ⟨Elkies28.K28Z037.datum320.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147819 : Fin 149155) 1086607
    Elkies28.K28Z037.datum320.translatedRoot Elkies28.K28Z037.datum321.translatedRoot Elkies28.K28Z037.datum322.translatedRoot
    Elkies28.K28Z037.datum320.exponent Elkies28.K28Z037.datum321.exponent Elkies28.K28Z037.datum322.exponent
    Elkies28.K28Z037.datum320.root Elkies28.K28Z037.datum321.root Elkies28.K28Z037.datum322.root
    84737 84738 84739
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum320 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨137, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum320 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum320 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum320 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum320 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84737, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum321 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨138, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum321 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum321 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum321 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum321 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84738, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum322 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨139, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum322 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum322 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum322 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum322 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84739, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147819) =
      [(84737, 2), (84738, 2), (84739, 2)])

/-- Fully split scalar CSR row 147820, above 1086641. -/
theorem row_147820 : ordinaryPi (FullData.A.row (147820 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086641) := ⟨Elkies28.K28Z037.datum324.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147820 : Fin 149155) 1086641
    Elkies28.K28Z037.datum324.translatedRoot Elkies28.K28Z037.datum325.translatedRoot Elkies28.K28Z037.datum326.translatedRoot
    Elkies28.K28Z037.datum324.exponent Elkies28.K28Z037.datum325.exponent Elkies28.K28Z037.datum326.exponent
    Elkies28.K28Z037.datum324.root Elkies28.K28Z037.datum325.root Elkies28.K28Z037.datum326.root
    84741 84742 84743
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum324 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨141, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum324 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum324 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum324 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum324 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84741, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum325 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨142, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum325 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum325 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum325 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum325 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84742, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum326 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨143, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum326 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum326 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum326 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum326 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84743, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147820) =
      [(84741, 2), (84742, 2), (84743, 2)])

/-- Fully split scalar CSR row 147821, above 1086763. -/
theorem row_147821 : ordinaryPi (FullData.A.row (147821 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086763) := ⟨Elkies28.K28Z037.datum330.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147821 : Fin 149155) 1086763
    Elkies28.K28Z037.datum330.translatedRoot Elkies28.K28Z037.datum331.translatedRoot Elkies28.K28Z037.datum332.translatedRoot
    Elkies28.K28Z037.datum330.exponent Elkies28.K28Z037.datum331.exponent Elkies28.K28Z037.datum332.exponent
    Elkies28.K28Z037.datum330.root Elkies28.K28Z037.datum331.root Elkies28.K28Z037.datum332.root
    84747 84748 84749
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum330 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨147, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum330 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum330 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum330 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum330 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84747, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum331 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨148, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum331 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum331 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum331 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum331 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84748, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum332 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨149, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum332 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum332 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum332 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum332 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84749, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147821) =
      [(84747, 2), (84748, 2), (84749, 2)])

/-- Fully split scalar CSR row 147822, above 1086817. -/
theorem row_147822 : ordinaryPi (FullData.A.row (147822 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086817) := ⟨Elkies28.K28Z037.datum336.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147822 : Fin 149155) 1086817
    Elkies28.K28Z037.datum336.translatedRoot Elkies28.K28Z037.datum337.translatedRoot Elkies28.K28Z037.datum338.translatedRoot
    Elkies28.K28Z037.datum336.exponent Elkies28.K28Z037.datum337.exponent Elkies28.K28Z037.datum338.exponent
    Elkies28.K28Z037.datum336.root Elkies28.K28Z037.datum337.root Elkies28.K28Z037.datum338.root
    84753 84754 84755
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum336 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨153, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum336 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum336 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum336 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum336 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84753, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum337 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨154, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum337 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum337 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum337 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum337 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84754, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum338 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨155, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum338 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum338 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum338 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum338 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84755, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147822) =
      [(84753, 2), (84754, 2), (84755, 2)])

/-- Fully split scalar CSR row 147823, above 1086937. -/
theorem row_147823 : ordinaryPi (FullData.A.row (147823 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086937) := ⟨Elkies28.K28Z037.datum345.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147823 : Fin 149155) 1086937
    Elkies28.K28Z037.datum345.translatedRoot Elkies28.K28Z037.datum346.translatedRoot Elkies28.K28Z037.datum347.translatedRoot
    Elkies28.K28Z037.datum345.exponent Elkies28.K28Z037.datum346.exponent Elkies28.K28Z037.datum347.exponent
    Elkies28.K28Z037.datum345.root Elkies28.K28Z037.datum346.root Elkies28.K28Z037.datum347.root
    84762 84763 84764
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum345 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨162, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum345 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum345 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum345 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum345 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84762, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum346 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨163, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum346 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum346 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum346 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum346 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84763, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum347 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨164, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum347 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum347 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum347 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum347 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84764, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147823) =
      [(84762, 2), (84763, 2), (84764, 2)])

/-- Fully split scalar CSR row 147824, above 1086989. -/
theorem row_147824 : ordinaryPi (FullData.A.row (147824 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1086989) := ⟨Elkies28.K28Z037.datum348.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147824 : Fin 149155) 1086989
    Elkies28.K28Z037.datum348.translatedRoot Elkies28.K28Z037.datum349.translatedRoot Elkies28.K28Z037.datum350.translatedRoot
    Elkies28.K28Z037.datum348.exponent Elkies28.K28Z037.datum349.exponent Elkies28.K28Z037.datum350.exponent
    Elkies28.K28Z037.datum348.root Elkies28.K28Z037.datum349.root Elkies28.K28Z037.datum350.root
    84765 84766 84767
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum348 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨165, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum348 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum348 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum348 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum348 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84765, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum349 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨166, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum349 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum349 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum349 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum349 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84766, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum350 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨167, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum350 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum350 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum350 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum350 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84767, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147824) =
      [(84765, 2), (84766, 2), (84767, 2)])

/-- Fully split scalar CSR row 147825, above 1087241. -/
theorem row_147825 : ordinaryPi (FullData.A.row (147825 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1087241) := ⟨Elkies28.K28Z037.datum356.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147825 : Fin 149155) 1087241
    Elkies28.K28Z037.datum356.translatedRoot Elkies28.K28Z037.datum357.translatedRoot Elkies28.K28Z037.datum358.translatedRoot
    Elkies28.K28Z037.datum356.exponent Elkies28.K28Z037.datum357.exponent Elkies28.K28Z037.datum358.exponent
    Elkies28.K28Z037.datum356.root Elkies28.K28Z037.datum357.root Elkies28.K28Z037.datum358.root
    84773 84774 84775
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum356 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨173, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum356 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum356 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum356 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum356 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84773, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum357 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨174, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum357 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum357 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum357 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum357 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84774, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum358 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨175, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum358 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum358 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum358 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum358 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84775, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147825) =
      [(84773, 2), (84774, 2), (84775, 2)])

/-- Fully split scalar CSR row 147826, above 1087309. -/
theorem row_147826 : ordinaryPi (FullData.A.row (147826 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1087309) := ⟨Elkies28.K28Z037.datum363.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147826 : Fin 149155) 1087309
    Elkies28.K28Z037.datum363.translatedRoot Elkies28.K28Z037.datum364.translatedRoot Elkies28.K28Z037.datum365.translatedRoot
    Elkies28.K28Z037.datum363.exponent Elkies28.K28Z037.datum364.exponent Elkies28.K28Z037.datum365.exponent
    Elkies28.K28Z037.datum363.root Elkies28.K28Z037.datum364.root Elkies28.K28Z037.datum365.root
    84780 84781 84782
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum363 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨180, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum363 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum363 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum363 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum363 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84780, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum364 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨181, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum364 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum364 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum364 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum364 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84781, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum365 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨182, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum365 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum365 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum365 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum365 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84782, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147826) =
      [(84780, 2), (84781, 2), (84782, 2)])

/-- Fully split scalar CSR row 147827, above 1087519. -/
theorem row_147827 : ordinaryPi (FullData.A.row (147827 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1087519) := ⟨Elkies28.K28Z037.datum374.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147827 : Fin 149155) 1087519
    Elkies28.K28Z037.datum374.translatedRoot Elkies28.K28Z037.datum375.translatedRoot Elkies28.K28Z037.datum376.translatedRoot
    Elkies28.K28Z037.datum374.exponent Elkies28.K28Z037.datum375.exponent Elkies28.K28Z037.datum376.exponent
    Elkies28.K28Z037.datum374.root Elkies28.K28Z037.datum375.root Elkies28.K28Z037.datum376.root
    84791 84792 84793
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum374 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨191, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum374 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum374 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum374 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum374 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84791, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum375 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨192, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum375 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum375 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum375 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum375 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84792, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum376 ∈ Elkies28.K28C423.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨193, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum376 ∈ Elkies28.K28T00N052.rawData := by
        rw [Elkies28.K28T00N052.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hc)
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum376 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hn))))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum376 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum376 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84793, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147827) =
      [(84791, 2), (84792, 2), (84793, 2)])

/-- Fully split scalar CSR row 147828, above 1087729. -/
theorem row_147828 : ordinaryPi (FullData.A.row (147828 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1087729) := ⟨Elkies28.K28Z037.datum384.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147828 : Fin 149155) 1087729
    Elkies28.K28Z037.datum384.translatedRoot Elkies28.K28Z037.datum385.translatedRoot Elkies28.K28Z037.datum386.translatedRoot
    Elkies28.K28Z037.datum384.exponent Elkies28.K28Z037.datum385.exponent Elkies28.K28Z037.datum386.exponent
    Elkies28.K28Z037.datum384.root Elkies28.K28Z037.datum385.root Elkies28.K28Z037.datum386.root
    84801 84802 84803
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum384 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨1, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum384 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum384 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum384 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum384 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84801, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum385 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨2, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum385 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum385 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum385 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum385 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84802, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum386 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨3, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum386 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum386 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum386 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum386 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84803, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147828) =
      [(84801, 2), (84802, 2), (84803, 2)])

/-- Fully split scalar CSR row 147829, above 1088027. -/
theorem row_147829 : ordinaryPi (FullData.A.row (147829 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088027) := ⟨Elkies28.K28Z037.datum402.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147829 : Fin 149155) 1088027
    Elkies28.K28Z037.datum402.translatedRoot Elkies28.K28Z037.datum403.translatedRoot Elkies28.K28Z037.datum404.translatedRoot
    Elkies28.K28Z037.datum402.exponent Elkies28.K28Z037.datum403.exponent Elkies28.K28Z037.datum404.exponent
    Elkies28.K28Z037.datum402.root Elkies28.K28Z037.datum403.root Elkies28.K28Z037.datum404.root
    84819 84820 84821
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum402 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨19, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum402 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum402 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum402 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum402 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84819, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum403 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨20, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum403 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum403 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum403 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum403 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84820, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum404 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨21, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum404 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum404 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum404 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum404 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84821, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147829) =
      [(84819, 2), (84820, 2), (84821, 2)])

/-- Fully split scalar CSR row 147830, above 1088039. -/
theorem row_147830 : ordinaryPi (FullData.A.row (147830 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088039) := ⟨Elkies28.K28Z037.datum405.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147830 : Fin 149155) 1088039
    Elkies28.K28Z037.datum405.translatedRoot Elkies28.K28Z037.datum406.translatedRoot Elkies28.K28Z037.datum407.translatedRoot
    Elkies28.K28Z037.datum405.exponent Elkies28.K28Z037.datum406.exponent Elkies28.K28Z037.datum407.exponent
    Elkies28.K28Z037.datum405.root Elkies28.K28Z037.datum406.root Elkies28.K28Z037.datum407.root
    84822 84823 84824
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum405 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨22, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum405 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum405 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum405 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum405 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84822, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum406 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨23, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum406 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum406 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum406 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum406 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84823, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum407 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨24, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum407 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum407 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum407 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum407 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84824, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147830) =
      [(84822, 2), (84823, 2), (84824, 2)])

/-- Fully split scalar CSR row 147831, above 1088081. -/
theorem row_147831 : ordinaryPi (FullData.A.row (147831 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088081) := ⟨Elkies28.K28Z037.datum410.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147831 : Fin 149155) 1088081
    Elkies28.K28Z037.datum410.translatedRoot Elkies28.K28Z037.datum411.translatedRoot Elkies28.K28Z037.datum412.translatedRoot
    Elkies28.K28Z037.datum410.exponent Elkies28.K28Z037.datum411.exponent Elkies28.K28Z037.datum412.exponent
    Elkies28.K28Z037.datum410.root Elkies28.K28Z037.datum411.root Elkies28.K28Z037.datum412.root
    84827 84828 84829
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum410 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨27, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum410 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum410 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum410 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum410 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84827, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum411 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨28, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum411 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum411 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum411 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum411 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84828, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum412 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨29, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum412 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum412 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum412 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum412 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84829, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147831) =
      [(84827, 2), (84828, 2), (84829, 2)])

/-- Fully split scalar CSR row 147832, above 1088239. -/
theorem row_147832 : ordinaryPi (FullData.A.row (147832 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088239) := ⟨Elkies28.K28Z037.datum417.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147832 : Fin 149155) 1088239
    Elkies28.K28Z037.datum417.translatedRoot Elkies28.K28Z037.datum418.translatedRoot Elkies28.K28Z037.datum419.translatedRoot
    Elkies28.K28Z037.datum417.exponent Elkies28.K28Z037.datum418.exponent Elkies28.K28Z037.datum419.exponent
    Elkies28.K28Z037.datum417.root Elkies28.K28Z037.datum418.root Elkies28.K28Z037.datum419.root
    84834 84835 84836
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum417 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨34, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum417 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum417 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum417 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum417 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84834, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum418 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨35, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum418 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum418 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum418 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum418 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84835, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum419 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨36, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum419 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum419 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum419 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum419 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84836, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147832) =
      [(84834, 2), (84835, 2), (84836, 2)])

/-- Fully split scalar CSR row 147833, above 1088407. -/
theorem row_147833 : ordinaryPi (FullData.A.row (147833 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088407) := ⟨Elkies28.K28Z037.datum425.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147833 : Fin 149155) 1088407
    Elkies28.K28Z037.datum425.translatedRoot Elkies28.K28Z037.datum426.translatedRoot Elkies28.K28Z037.datum427.translatedRoot
    Elkies28.K28Z037.datum425.exponent Elkies28.K28Z037.datum426.exponent Elkies28.K28Z037.datum427.exponent
    Elkies28.K28Z037.datum425.root Elkies28.K28Z037.datum426.root Elkies28.K28Z037.datum427.root
    84842 84843 84844
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum425 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨42, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum425 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum425 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum425 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum425 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84842, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum426 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨43, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum426 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum426 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum426 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum426 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84843, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum427 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨44, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum427 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum427 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum427 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum427 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84844, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147833) =
      [(84842, 2), (84843, 2), (84844, 2)])

/-- Fully split scalar CSR row 147834, above 1088431. -/
theorem row_147834 : ordinaryPi (FullData.A.row (147834 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088431) := ⟨Elkies28.K28Z037.datum428.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147834 : Fin 149155) 1088431
    Elkies28.K28Z037.datum428.translatedRoot Elkies28.K28Z037.datum429.translatedRoot Elkies28.K28Z037.datum430.translatedRoot
    Elkies28.K28Z037.datum428.exponent Elkies28.K28Z037.datum429.exponent Elkies28.K28Z037.datum430.exponent
    Elkies28.K28Z037.datum428.root Elkies28.K28Z037.datum429.root Elkies28.K28Z037.datum430.root
    84845 84846 84847
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum428 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨45, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum428 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum428 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum428 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum428 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84845, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum429 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨46, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum429 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum429 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum429 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum429 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84846, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum430 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨47, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum430 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum430 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum430 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum430 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84847, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147834) =
      [(84845, 2), (84846, 2), (84847, 2)])

/-- Fully split scalar CSR row 147835, above 1088447. -/
theorem row_147835 : ordinaryPi (FullData.A.row (147835 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088447) := ⟨Elkies28.K28Z037.datum432.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147835 : Fin 149155) 1088447
    Elkies28.K28Z037.datum432.translatedRoot Elkies28.K28Z037.datum433.translatedRoot Elkies28.K28Z037.datum434.translatedRoot
    Elkies28.K28Z037.datum432.exponent Elkies28.K28Z037.datum433.exponent Elkies28.K28Z037.datum434.exponent
    Elkies28.K28Z037.datum432.root Elkies28.K28Z037.datum433.root Elkies28.K28Z037.datum434.root
    84849 84850 84851
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum432 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨49, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum432 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum432 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum432 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum432 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84849, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum433 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨50, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum433 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum433 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum433 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum433 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84850, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum434 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨51, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum434 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum434 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum434 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum434 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84851, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147835) =
      [(84849, 2), (84850, 2), (84851, 2)])

/-- Fully split scalar CSR row 147836, above 1088569. -/
theorem row_147836 : ordinaryPi (FullData.A.row (147836 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088569) := ⟨Elkies28.K28Z037.datum441.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147836 : Fin 149155) 1088569
    Elkies28.K28Z037.datum441.translatedRoot Elkies28.K28Z037.datum442.translatedRoot Elkies28.K28Z037.datum443.translatedRoot
    Elkies28.K28Z037.datum441.exponent Elkies28.K28Z037.datum442.exponent Elkies28.K28Z037.datum443.exponent
    Elkies28.K28Z037.datum441.root Elkies28.K28Z037.datum442.root Elkies28.K28Z037.datum443.root
    84858 84859 84860
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum441 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨58, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum441 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum441 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum441 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum441 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84858, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum442 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨59, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum442 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum442 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum442 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum442 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84859, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum443 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨60, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum443 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum443 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum443 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum443 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84860, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147836) =
      [(84858, 2), (84859, 2), (84860, 2)])

/-- Fully split scalar CSR row 147837, above 1088603. -/
theorem row_147837 : ordinaryPi (FullData.A.row (147837 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088603) := ⟨Elkies28.K28Z037.datum444.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147837 : Fin 149155) 1088603
    Elkies28.K28Z037.datum444.translatedRoot Elkies28.K28Z037.datum445.translatedRoot Elkies28.K28Z037.datum446.translatedRoot
    Elkies28.K28Z037.datum444.exponent Elkies28.K28Z037.datum445.exponent Elkies28.K28Z037.datum446.exponent
    Elkies28.K28Z037.datum444.root Elkies28.K28Z037.datum445.root Elkies28.K28Z037.datum446.root
    84861 84862 84863
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum444 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨61, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum444 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum444 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum444 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum444 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84861, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum445 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨62, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum445 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum445 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum445 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum445 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84862, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum446 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨63, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum446 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum446 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum446 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum446 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84863, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147837) =
      [(84861, 2), (84862, 2), (84863, 2)])

/-- Fully split scalar CSR row 147838, above 1088623. -/
theorem row_147838 : ordinaryPi (FullData.A.row (147838 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088623) := ⟨Elkies28.K28Z037.datum449.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147838 : Fin 149155) 1088623
    Elkies28.K28Z037.datum449.translatedRoot Elkies28.K28Z037.datum450.translatedRoot Elkies28.K28Z037.datum451.translatedRoot
    Elkies28.K28Z037.datum449.exponent Elkies28.K28Z037.datum450.exponent Elkies28.K28Z037.datum451.exponent
    Elkies28.K28Z037.datum449.root Elkies28.K28Z037.datum450.root Elkies28.K28Z037.datum451.root
    84866 84867 84868
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum449 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨66, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum449 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum449 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum449 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum449 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84866, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum450 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨67, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum450 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum450 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum450 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum450 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84867, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum451 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨68, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum451 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum451 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum451 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum451 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84868, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147838) =
      [(84866, 2), (84867, 2), (84868, 2)])

/-- Fully split scalar CSR row 147839, above 1088669. -/
theorem row_147839 : ordinaryPi (FullData.A.row (147839 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088669) := ⟨Elkies28.K28Z037.datum454.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147839 : Fin 149155) 1088669
    Elkies28.K28Z037.datum454.translatedRoot Elkies28.K28Z037.datum455.translatedRoot Elkies28.K28Z037.datum456.translatedRoot
    Elkies28.K28Z037.datum454.exponent Elkies28.K28Z037.datum455.exponent Elkies28.K28Z037.datum456.exponent
    Elkies28.K28Z037.datum454.root Elkies28.K28Z037.datum455.root Elkies28.K28Z037.datum456.root
    84871 84872 84873
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum454 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨71, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum454 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum454 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum454 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum454 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84871, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum455 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨72, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum455 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum455 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum455 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum455 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84872, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum456 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨73, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum456 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum456 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum456 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum456 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84873, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147839) =
      [(84871, 2), (84872, 2), (84873, 2)])

/-- Fully split scalar CSR row 147840, above 1088839. -/
theorem row_147840 : ordinaryPi (FullData.A.row (147840 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088839) := ⟨Elkies28.K28Z037.datum461.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147840 : Fin 149155) 1088839
    Elkies28.K28Z037.datum461.translatedRoot Elkies28.K28Z037.datum462.translatedRoot Elkies28.K28Z037.datum463.translatedRoot
    Elkies28.K28Z037.datum461.exponent Elkies28.K28Z037.datum462.exponent Elkies28.K28Z037.datum463.exponent
    Elkies28.K28Z037.datum461.root Elkies28.K28Z037.datum462.root Elkies28.K28Z037.datum463.root
    84878 84879 84880
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum461 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨78, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum461 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum461 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum461 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum461 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84878, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum462 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨79, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum462 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum462 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum462 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum462 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84879, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum463 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨80, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum463 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum463 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum463 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum463 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84880, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147840) =
      [(84878, 2), (84879, 2), (84880, 2)])

/-- Fully split scalar CSR row 147841, above 1088917. -/
theorem row_147841 : ordinaryPi (FullData.A.row (147841 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1088917) := ⟨Elkies28.K28Z037.datum465.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147841 : Fin 149155) 1088917
    Elkies28.K28Z037.datum465.translatedRoot Elkies28.K28Z037.datum466.translatedRoot Elkies28.K28Z037.datum467.translatedRoot
    Elkies28.K28Z037.datum465.exponent Elkies28.K28Z037.datum466.exponent Elkies28.K28Z037.datum467.exponent
    Elkies28.K28Z037.datum465.root Elkies28.K28Z037.datum466.root Elkies28.K28Z037.datum467.root
    84882 84883 84884
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum465 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨82, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum465 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum465 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum465 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum465 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84882, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum466 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨83, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum466 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum466 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum466 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum466 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84883, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum467 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨84, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum467 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum467 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum467 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum467 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84884, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147841) =
      [(84882, 2), (84883, 2), (84884, 2)])

/-- Fully split scalar CSR row 147842, above 1089047. -/
theorem row_147842 : ordinaryPi (FullData.A.row (147842 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089047) := ⟨Elkies28.K28Z037.datum472.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147842 : Fin 149155) 1089047
    Elkies28.K28Z037.datum472.translatedRoot Elkies28.K28Z037.datum473.translatedRoot Elkies28.K28Z037.datum474.translatedRoot
    Elkies28.K28Z037.datum472.exponent Elkies28.K28Z037.datum473.exponent Elkies28.K28Z037.datum474.exponent
    Elkies28.K28Z037.datum472.root Elkies28.K28Z037.datum473.root Elkies28.K28Z037.datum474.root
    84889 84890 84891
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum472 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨89, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum472 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum472 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum472 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum472 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84889, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum473 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨90, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum473 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum473 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum473 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum473 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84890, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum474 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨91, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum474 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum474 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum474 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum474 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84891, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147842) =
      [(84889, 2), (84890, 2), (84891, 2)])

/-- Fully split scalar CSR row 147843, above 1089191. -/
theorem row_147843 : ordinaryPi (FullData.A.row (147843 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089191) := ⟨Elkies28.K28Z037.datum477.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147843 : Fin 149155) 1089191
    Elkies28.K28Z037.datum477.translatedRoot Elkies28.K28Z037.datum478.translatedRoot Elkies28.K28Z037.datum479.translatedRoot
    Elkies28.K28Z037.datum477.exponent Elkies28.K28Z037.datum478.exponent Elkies28.K28Z037.datum479.exponent
    Elkies28.K28Z037.datum477.root Elkies28.K28Z037.datum478.root Elkies28.K28Z037.datum479.root
    84894 84895 84896
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum477 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨94, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum477 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum477 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum477 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum477 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84894, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum478 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨95, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum478 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum478 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum478 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum478 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84895, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum479 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨96, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum479 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum479 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum479 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum479 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84896, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147843) =
      [(84894, 2), (84895, 2), (84896, 2)])

/-- Fully split scalar CSR row 147844, above 1089197. -/
theorem row_147844 : ordinaryPi (FullData.A.row (147844 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089197) := ⟨Elkies28.K28Z037.datum480.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147844 : Fin 149155) 1089197
    Elkies28.K28Z037.datum480.translatedRoot Elkies28.K28Z037.datum481.translatedRoot Elkies28.K28Z037.datum482.translatedRoot
    Elkies28.K28Z037.datum480.exponent Elkies28.K28Z037.datum481.exponent Elkies28.K28Z037.datum482.exponent
    Elkies28.K28Z037.datum480.root Elkies28.K28Z037.datum481.root Elkies28.K28Z037.datum482.root
    84897 84898 84899
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum480 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨97, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum480 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum480 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum480 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum480 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84897, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum481 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨98, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum481 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum481 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum481 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum481 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84898, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum482 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨99, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum482 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum482 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum482 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum482 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84899, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147844) =
      [(84897, 2), (84898, 2), (84899, 2)])

/-- Fully split scalar CSR row 147845, above 1089383. -/
theorem row_147845 : ordinaryPi (FullData.A.row (147845 : Fin 149155)) = 0 := by
  letI : Fact (Nat.Prime 1089383) := ⟨Elkies28.K28Z037.datum486.prime⟩
  exact ordinaryPi_A_row_of_three_roots_sparse (147845 : Fin 149155) 1089383
    Elkies28.K28Z037.datum486.translatedRoot Elkies28.K28Z037.datum487.translatedRoot Elkies28.K28Z037.datum488.translatedRoot
    Elkies28.K28Z037.datum486.exponent Elkies28.K28Z037.datum487.exponent Elkies28.K28Z037.datum488.exponent
    Elkies28.K28Z037.datum486.root Elkies28.K28Z037.datum487.root Elkies28.K28Z037.datum488.root
    84903 84904 84905
    (by decide)
    (by decide)
    (by decide)
    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum486 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨103, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum486 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum486 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum486 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum486 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84903, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum487 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨104, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum487 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum487 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum487 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum487 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84904, by decide⟩ (by decide))

    (by
      have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum488 ∈ Elkies28.K28C424.rawData := by
        apply List.mem_iff_getElem.mpr
        exact ⟨105, by decide, rfl⟩
      have hn : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum488 ∈ Elkies28.K28T00N053.rawData := by
        rw [Elkies28.K28T00N053.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
      have hm : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum488 ∈ Elkies28.K28T01N006.rawData := by
        rw [Elkies28.K28T01N006.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl (Or.inr hn)))
      have hr : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum488 ∈ rawData := by
        change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum488 ∈ Elkies28.K28T02N000.rawData
        rw [Elkies28.K28T02N000.rawData]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inr hm))
      exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem hr ⟨84905, by decide⟩ (by decide))

    (by decide)
    (by decide)
    (by decide)
    (by decide) (by decide +kernel : Elkies28.PackedCSR.decode 131072 32 (FullData.rowCode 147845) =
      [(84903, 2), (84904, 2), (84905, 2)])
end
end Elkies28.K28ScalarFactorization.Rows
