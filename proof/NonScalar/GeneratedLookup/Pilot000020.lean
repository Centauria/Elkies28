-- Generated independently by scripts/non-scalar/generate_pilot_lookup.py; do not edit.
-- Complete signed rows 0 through 19; all Fin values are zero-based.
-- Coordinates and original identities come from the packed FullData payload.
-- No prime-ideal injectivity or CSR-order distinctness is assumed.
import K28RawPrimeLookupFinal

namespace Elkies28.NonScalar.GeneratedLookup.Pilot000020

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- One signed sparse-row choice in retained and original coordinates. -/
structure SignedColumnChoice where
  retainedColumn : Fin 92638
  originalColumn : Fin 92945
  exponent : ℤ

/-- Every nonzero signed entry of genuine row 0, in increasing retained order. -/
def row00000_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨0, by decide⟩
    originalColumn := ⟨0, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨5, by decide⟩
    originalColumn := ⟨5, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨121, by decide⟩
    originalColumn := ⟨121, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨331, by decide⟩
    originalColumn := ⟨331, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨928, by decide⟩
    originalColumn := ⟨928, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨933, by decide⟩
    originalColumn := ⟨933, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1090, by decide⟩
    originalColumn := ⟨1090, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1917, by decide⟩
    originalColumn := ⟨1917, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2779, by decide⟩
    originalColumn := ⟨2779, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨10643, by decide⟩
    originalColumn := ⟨10643, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨22557, by decide⟩
    originalColumn := ⟨22557, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨24269, by decide⟩
    originalColumn := ⟨24269, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨32632, by decide⟩
    originalColumn := ⟨32632, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨46750, by decide⟩
    originalColumn := ⟨46754, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 0 maps to original 0; CSR exponent 1. -/
theorem row00000_keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem row00000_ordinaryPrime_00000 :
    K28OrdinaryPresentation.ordinaryPrime ⟨0, by decide⟩ =
      Elkies28.K28Special.column000.prime := by
  have hc : Elkies28.K28Special.column000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨0, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨0, by decide⟩) =
    Elkies28.K28Special.column000.prime
  rw [row00000_keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00000_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00000_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00000_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 5 maps to original 5; CSR exponent 1. -/
theorem row00000_keep_00005 : FullData.keep ⟨5, by decide⟩ = ⟨5, by decide⟩ := by
  decide +kernel

/-- Original 5: p = 5, raw root = special, raw block offset 5. -/
theorem row00000_ordinaryPrime_00005 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5, by decide⟩ =
      Elkies28.K28Special.column005.prime := by
  have hc : Elkies28.K28Special.column005 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨5, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column005 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column005 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column005 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column005 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5, by decide⟩) =
    Elkies28.K28Special.column005.prime
  rw [row00000_keep_00005]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00000_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00000_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00000_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00000_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00000_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00000_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00000_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00000_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00000_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00000_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00000_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00000_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00000_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00000_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00000_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00000_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00000_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00000_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 121 maps to original 121; CSR exponent 1. -/
theorem row00000_keep_00121 : FullData.keep ⟨121, by decide⟩ = ⟨121, by decide⟩ := by
  decide +kernel

/-- Original 121: p = 619, raw root = 116, raw block offset 121. -/
theorem row00000_ordinaryPrime_00121 :
    K28OrdinaryPresentation.ordinaryPrime ⟨121, by decide⟩ =
      Elkies28.K28R000.datum106.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨121, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum106 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨121, by decide⟩) =
    Elkies28.K28R000.datum106.primeIdeal
  rw [row00000_keep_00121]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨121, by decide⟩ (by decide)

/-- Retained 331 maps to original 331; CSR exponent 1. -/
theorem row00000_keep_00331 : FullData.keep ⟨331, by decide⟩ = ⟨331, by decide⟩ := by
  decide +kernel

/-- Original 331: p = 2203, raw root = 1353, raw block offset 131. -/
theorem row00000_ordinaryPrime_00331 :
    K28OrdinaryPresentation.ordinaryPrime ⟨331, by decide⟩ =
      Elkies28.K28R001.datum116.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum116 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨131, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum116 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum116 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum116 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum116 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨331, by decide⟩) =
    Elkies28.K28R001.datum116.primeIdeal
  rw [row00000_keep_00331]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨331, by decide⟩ (by decide)

/-- Retained 928 maps to original 928; CSR exponent 1. -/
theorem row00000_keep_00928 : FullData.keep ⟨928, by decide⟩ = ⟨928, by decide⟩ := by
  decide +kernel

/-- Original 928: p = 7193, raw root = 7138, raw block offset 128. -/
theorem row00000_ordinaryPrime_00928 :
    K28OrdinaryPresentation.ordinaryPrime ⟨928, by decide⟩ =
      Elkies28.K28R004.datum113.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum113 ∈ Elkies28.K28C004.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨128, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum113 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum113 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum113 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R004.datum113 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨928, by decide⟩) =
    Elkies28.K28R004.datum113.primeIdeal
  rw [row00000_keep_00928]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨928, by decide⟩ (by decide)

/-- Retained 933 maps to original 933; CSR exponent 1. -/
theorem row00000_keep_00933 : FullData.keep ⟨933, by decide⟩ = ⟨933, by decide⟩ := by
  decide +kernel

/-- Original 933: p = 7283, raw root = 1429, raw block offset 133. -/
theorem row00000_ordinaryPrime_00933 :
    K28OrdinaryPresentation.ordinaryPrime ⟨933, by decide⟩ =
      Elkies28.K28R004.datum118.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum118 ∈ Elkies28.K28C004.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨133, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum118 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum118 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum118 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R004.datum118 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨933, by decide⟩) =
    Elkies28.K28R004.datum118.primeIdeal
  rw [row00000_keep_00933]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨933, by decide⟩ (by decide)

/-- Retained 1090 maps to original 1090; CSR exponent 1. -/
theorem row00000_keep_01090 : FullData.keep ⟨1090, by decide⟩ = ⟨1090, by decide⟩ := by
  decide +kernel

/-- Original 1090: p = 8747, raw root = 5441, raw block offset 90. -/
theorem row00000_ordinaryPrime_01090 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1090, by decide⟩ =
      Elkies28.K28R005.datum075.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum075 ∈ Elkies28.K28C005.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨90, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum075 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum075 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum075 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R005.datum075 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1090, by decide⟩) =
    Elkies28.K28R005.datum075.primeIdeal
  rw [row00000_keep_01090]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1090, by decide⟩ (by decide)

/-- Retained 1917 maps to original 1917; CSR exponent 1. -/
theorem row00000_keep_01917 : FullData.keep ⟨1917, by decide⟩ = ⟨1917, by decide⟩ := by
  decide +kernel

/-- Original 1917: p = 16607, raw root = 6359, raw block offset 117. -/
theorem row00000_ordinaryPrime_01917 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1917, by decide⟩ =
      Elkies28.K28R009.datum102.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28C009.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨117, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum102 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1917, by decide⟩) =
    Elkies28.K28R009.datum102.primeIdeal
  rw [row00000_keep_01917]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1917, by decide⟩ (by decide)

/-- Retained 2779 maps to original 2779; CSR exponent 1. -/
theorem row00000_keep_02779 : FullData.keep ⟨2779, by decide⟩ = ⟨2779, by decide⟩ := by
  decide +kernel

/-- Original 2779: p = 25153, raw root = 23980, raw block offset 179. -/
theorem row00000_ordinaryPrime_02779 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2779, by decide⟩ =
      Elkies28.K28R013.datum164.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum164 ∈ Elkies28.K28C013.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨179, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum164 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum164 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum164 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R013.datum164 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2779, by decide⟩) =
    Elkies28.K28R013.datum164.primeIdeal
  rw [row00000_keep_02779]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2779, by decide⟩ (by decide)

/-- Retained 10643 maps to original 10643; CSR exponent 1. -/
theorem row00000_keep_10643 : FullData.keep ⟨10643, by decide⟩ = ⟨10643, by decide⟩ := by
  decide +kernel

/-- Original 10643: p = 112663, raw root = 77493, raw block offset 43. -/
theorem row00000_ordinaryPrime_10643 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10643, by decide⟩ =
      Elkies28.K28R053.datum026.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28C053.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨43, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28T00N006.rawData := by
    rw [Elkies28.K28T00N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum026 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10643, by decide⟩) =
    Elkies28.K28R053.datum026.primeIdeal
  rw [row00000_keep_10643]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10643, by decide⟩ (by decide)

/-- Retained 22557 maps to original 22557; CSR exponent 1. -/
theorem row00000_keep_22557 : FullData.keep ⟨22557, by decide⟩ = ⟨22557, by decide⟩ := by
  decide +kernel

/-- Original 22557: p = 256181, raw root = 40745, raw block offset 157. -/
theorem row00000_ordinaryPrime_22557 :
    K28OrdinaryPresentation.ordinaryPrime ⟨22557, by decide⟩ =
      Elkies28.K28Q012.datum340.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum340 ∈ Elkies28.K28C112.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨157, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum340 ∈ Elkies28.K28T00N014.rawData := by
    rw [Elkies28.K28T00N014.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum340 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum340 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum340 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨22557, by decide⟩) =
    Elkies28.K28Q012.datum340.primeIdeal
  rw [row00000_keep_22557]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨22557, by decide⟩ (by decide)

/-- Retained 24269 maps to original 24269; CSR exponent 1. -/
theorem row00000_keep_24269 : FullData.keep ⟨24269, by decide⟩ = ⟨24269, by decide⟩ := by
  decide +kernel

/-- Original 24269: p = 277883, raw root = 46908, raw block offset 69. -/
theorem row00000_ordinaryPrime_24269 :
    K28OrdinaryPresentation.ordinaryPrime ⟨24269, by decide⟩ =
      Elkies28.K28Q017.datum052.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28C121.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨69, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28T00N015.rawData := by
    rw [Elkies28.K28T00N015.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum052 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨24269, by decide⟩) =
    Elkies28.K28Q017.datum052.primeIdeal
  rw [row00000_keep_24269]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨24269, by decide⟩ (by decide)

/-- Retained 32632 maps to original 32632; CSR exponent 1. -/
theorem row00000_keep_32632 : FullData.keep ⟨32632, by decide⟩ = ⟨32632, by decide⟩ := by
  decide +kernel

/-- Original 32632: p = 385141, raw root = 147640, raw block offset 32. -/
theorem row00000_ordinaryPrime_32632 :
    K28OrdinaryPresentation.ordinaryPrime ⟨32632, by decide⟩ =
      Elkies28.K28Q038.datum015.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum015 ∈ Elkies28.K28C163.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨32, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum015 ∈ Elkies28.K28T00N020.rawData := by
    rw [Elkies28.K28T00N020.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum015 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum015 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum015 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨32632, by decide⟩) =
    Elkies28.K28Q038.datum015.primeIdeal
  rw [row00000_keep_32632]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨32632, by decide⟩ (by decide)

/-- Retained 46750 maps to original 46754; CSR exponent 1. -/
theorem row00000_keep_46750 : FullData.keep ⟨46750, by decide⟩ = ⟨46754, by decide⟩ := by
  decide +kernel

/-- Original 46754: p = 570233, raw root = 100589, raw block offset 154. -/
theorem row00000_ordinaryPrime_46750 :
    K28OrdinaryPresentation.ordinaryPrime ⟨46750, by decide⟩ =
      Elkies28.K28Q073.datum137.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28C233.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨154, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28T00N029.rawData := by
    rw [Elkies28.K28T00N029.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28T01N003.rawData := by
    rw [Elkies28.K28T01N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum137 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨46750, by decide⟩) =
    Elkies28.K28Q073.datum137.primeIdeal
  rw [row00000_keep_46750]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨46754, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 1, in increasing retained order. -/
def row00001_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨0, by decide⟩
    originalColumn := ⟨0, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨2, by decide⟩
    originalColumn := ⟨2, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨14, by decide⟩
    originalColumn := ⟨14, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨25, by decide⟩
    originalColumn := ⟨25, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨41, by decide⟩
    originalColumn := ⟨41, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨92, by decide⟩
    originalColumn := ⟨92, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨113, by decide⟩
    originalColumn := ⟨113, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨215, by decide⟩
    originalColumn := ⟨215, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨355, by decide⟩
    originalColumn := ⟨355, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1387, by decide⟩
    originalColumn := ⟨1387, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2909, by decide⟩
    originalColumn := ⟨2909, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨13346, by decide⟩
    originalColumn := ⟨13346, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨15644, by decide⟩
    originalColumn := ⟨15644, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨19120, by decide⟩
    originalColumn := ⟨19120, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨32092, by decide⟩
    originalColumn := ⟨32092, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨51866, by decide⟩
    originalColumn := ⟨51875, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 0 maps to original 0; CSR exponent 1. -/
theorem row00001_keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem row00001_ordinaryPrime_00000 :
    K28OrdinaryPresentation.ordinaryPrime ⟨0, by decide⟩ =
      Elkies28.K28Special.column000.prime := by
  have hc : Elkies28.K28Special.column000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨0, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨0, by decide⟩) =
    Elkies28.K28Special.column000.prime
  rw [row00001_keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00001_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00001_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00001_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 2 maps to original 2; CSR exponent 1. -/
theorem row00001_keep_00002 : FullData.keep ⟨2, by decide⟩ = ⟨2, by decide⟩ := by
  decide +kernel

/-- Original 2: p = 3, raw root = special, raw block offset 2. -/
theorem row00001_ordinaryPrime_00002 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2, by decide⟩ =
      Elkies28.K28Special.column002.prime := by
  have hc : Elkies28.K28Special.column002 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨2, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column002 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column002 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column002 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column002 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2, by decide⟩) =
    Elkies28.K28Special.column002.prime
  rw [row00001_keep_00002]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -2. -/
theorem row00001_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00001_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00001_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00001_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00001_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00001_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00001_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00001_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00001_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00001_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00001_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00001_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00001_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00001_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00001_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00001_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00001_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00001_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 14 maps to original 14; CSR exponent 1. -/
theorem row00001_keep_00014 : FullData.keep ⟨14, by decide⟩ = ⟨14, by decide⟩ := by
  decide +kernel

/-- Original 14: p = 19, raw root = special, raw block offset 14. -/
theorem row00001_ordinaryPrime_00014 :
    K28OrdinaryPresentation.ordinaryPrime ⟨14, by decide⟩ =
      Elkies28.K28Special.column014.prime := by
  have hc : Elkies28.K28Special.column014 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨14, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column014 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column014 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column014 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column014 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨14, by decide⟩) =
    Elkies28.K28Special.column014.prime
  rw [row00001_keep_00014]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨14, by decide⟩ (by decide)

/-- Retained 25 maps to original 25; CSR exponent 1. -/
theorem row00001_keep_00025 : FullData.keep ⟨25, by decide⟩ = ⟨25, by decide⟩ := by
  decide +kernel

/-- Original 25: p = 67, raw root = 51, raw block offset 25. -/
theorem row00001_ordinaryPrime_00025 :
    K28OrdinaryPresentation.ordinaryPrime ⟨25, by decide⟩ =
      Elkies28.K28R000.datum010.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨25, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨25, by decide⟩) =
    Elkies28.K28R000.datum010.primeIdeal
  rw [row00001_keep_00025]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨25, by decide⟩ (by decide)

/-- Retained 41 maps to original 41; CSR exponent 1. -/
theorem row00001_keep_00041 : FullData.keep ⟨41, by decide⟩ = ⟨41, by decide⟩ := by
  decide +kernel

/-- Original 41: p = 139, raw root = 48, raw block offset 41. -/
theorem row00001_ordinaryPrime_00041 :
    K28OrdinaryPresentation.ordinaryPrime ⟨41, by decide⟩ =
      Elkies28.K28R000.datum026.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨41, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨41, by decide⟩) =
    Elkies28.K28R000.datum026.primeIdeal
  rw [row00001_keep_00041]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨41, by decide⟩ (by decide)

/-- Retained 92 maps to original 92; CSR exponent 1. -/
theorem row00001_keep_00092 : FullData.keep ⟨92, by decide⟩ = ⟨92, by decide⟩ := by
  decide +kernel

/-- Original 92: p = 433, raw root = 428, raw block offset 92. -/
theorem row00001_ordinaryPrime_00092 :
    K28OrdinaryPresentation.ordinaryPrime ⟨92, by decide⟩ =
      Elkies28.K28R000.datum077.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨92, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum077 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨92, by decide⟩) =
    Elkies28.K28R000.datum077.primeIdeal
  rw [row00001_keep_00092]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨92, by decide⟩ (by decide)

/-- Retained 113 maps to original 113; CSR exponent 1. -/
theorem row00001_keep_00113 : FullData.keep ⟨113, by decide⟩ = ⟨113, by decide⟩ := by
  decide +kernel

/-- Original 113: p = 577, raw root = 156, raw block offset 113. -/
theorem row00001_ordinaryPrime_00113 :
    K28OrdinaryPresentation.ordinaryPrime ⟨113, by decide⟩ =
      Elkies28.K28R000.datum098.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨113, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum098 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨113, by decide⟩) =
    Elkies28.K28R000.datum098.primeIdeal
  rw [row00001_keep_00113]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨113, by decide⟩ (by decide)

/-- Retained 215 maps to original 215; CSR exponent 1. -/
theorem row00001_keep_00215 : FullData.keep ⟨215, by decide⟩ = ⟨215, by decide⟩ := by
  decide +kernel

/-- Original 215: p = 1153, raw root = 1113, raw block offset 15. -/
theorem row00001_ordinaryPrime_00215 :
    K28OrdinaryPresentation.ordinaryPrime ⟨215, by decide⟩ =
      Elkies28.K28R001.datum000.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨15, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨215, by decide⟩) =
    Elkies28.K28R001.datum000.primeIdeal
  rw [row00001_keep_00215]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨215, by decide⟩ (by decide)

/-- Retained 355 maps to original 355; CSR exponent 1. -/
theorem row00001_keep_00355 : FullData.keep ⟨355, by decide⟩ = ⟨355, by decide⟩ := by
  decide +kernel

/-- Original 355: p = 2357, raw root = 2179, raw block offset 155. -/
theorem row00001_ordinaryPrime_00355 :
    K28OrdinaryPresentation.ordinaryPrime ⟨355, by decide⟩ =
      Elkies28.K28R001.datum140.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨155, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum140 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨355, by decide⟩) =
    Elkies28.K28R001.datum140.primeIdeal
  rw [row00001_keep_00355]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨355, by decide⟩ (by decide)

/-- Retained 1387 maps to original 1387; CSR exponent 1. -/
theorem row00001_keep_01387 : FullData.keep ⟨1387, by decide⟩ = ⟨1387, by decide⟩ := by
  decide +kernel

/-- Original 1387: p = 11719, raw root = 5398, raw block offset 187. -/
theorem row00001_ordinaryPrime_01387 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1387, by decide⟩ =
      Elkies28.K28R006.datum172.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum172 ∈ Elkies28.K28C006.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨187, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum172 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum172 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum172 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R006.datum172 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1387, by decide⟩) =
    Elkies28.K28R006.datum172.primeIdeal
  rw [row00001_keep_01387]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1387, by decide⟩ (by decide)

/-- Retained 2909 maps to original 2909; CSR exponent 1. -/
theorem row00001_keep_02909 : FullData.keep ⟨2909, by decide⟩ = ⟨2909, by decide⟩ := by
  decide +kernel

/-- Original 2909: p = 26737, raw root = 23744, raw block offset 109. -/
theorem row00001_ordinaryPrime_02909 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2909, by decide⟩ =
      Elkies28.K28R014.datum094.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum094 ∈ Elkies28.K28C014.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨109, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum094 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum094 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum094 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R014.datum094 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2909, by decide⟩) =
    Elkies28.K28R014.datum094.primeIdeal
  rw [row00001_keep_02909]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2909, by decide⟩ (by decide)

/-- Retained 13346 maps to original 13346; CSR exponent 1. -/
theorem row00001_keep_13346 : FullData.keep ⟨13346, by decide⟩ = ⟨13346, by decide⟩ := by
  decide +kernel

/-- Original 13346: p = 143629, raw root = 118312, raw block offset 146. -/
theorem row00001_ordinaryPrime_13346 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13346, by decide⟩ =
      Elkies28.K28R066.datum129.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum129 ∈ Elkies28.K28C066.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨146, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum129 ∈ Elkies28.K28T00N008.rawData := by
    rw [Elkies28.K28T00N008.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum129 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R066.datum129 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R066.datum129 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13346, by decide⟩) =
    Elkies28.K28R066.datum129.primeIdeal
  rw [row00001_keep_13346]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13346, by decide⟩ (by decide)

/-- Retained 15644 maps to original 15644; CSR exponent 1. -/
theorem row00001_keep_15644 : FullData.keep ⟨15644, by decide⟩ = ⟨15644, by decide⟩ := by
  decide +kernel

/-- Original 15644: p = 170497, raw root = 39807, raw block offset 44. -/
theorem row00001_ordinaryPrime_15644 :
    K28OrdinaryPresentation.ordinaryPrime ⟨15644, by decide⟩ =
      Elkies28.K28R078.datum027.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum027 ∈ Elkies28.K28C078.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨44, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum027 ∈ Elkies28.K28T00N009.rawData := by
    rw [Elkies28.K28T00N009.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum027 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum027 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum027 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨15644, by decide⟩) =
    Elkies28.K28R078.datum027.primeIdeal
  rw [row00001_keep_15644]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨15644, by decide⟩ (by decide)

/-- Retained 19120 maps to original 19120; CSR exponent 1. -/
theorem row00001_keep_19120 : FullData.keep ⟨19120, by decide⟩ = ⟨19120, by decide⟩ := by
  decide +kernel

/-- Original 19120: p = 214031, raw root = 194257, raw block offset 120. -/
theorem row00001_ordinaryPrime_19120 :
    K28OrdinaryPresentation.ordinaryPrime ⟨19120, by decide⟩ =
      Elkies28.K28Q004.datum103.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28C095.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨120, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28T00N011.rawData := by
    rw [Elkies28.K28T00N011.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (hc))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum103 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨19120, by decide⟩) =
    Elkies28.K28Q004.datum103.primeIdeal
  rw [row00001_keep_19120]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨19120, by decide⟩ (by decide)

/-- Retained 32092 maps to original 32092; CSR exponent 1. -/
theorem row00001_keep_32092 : FullData.keep ⟨32092, by decide⟩ = ⟨32092, by decide⟩ := by
  decide +kernel

/-- Original 32092: p = 377963, raw root = 174111, raw block offset 92. -/
theorem row00001_ordinaryPrime_32092 :
    K28OrdinaryPresentation.ordinaryPrime ⟨32092, by decide⟩ =
      Elkies28.K28Q036.datum275.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum275 ∈ Elkies28.K28C160.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨92, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum275 ∈ Elkies28.K28T00N020.rawData := by
    rw [Elkies28.K28T00N020.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum275 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum275 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum275 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨32092, by decide⟩) =
    Elkies28.K28Q036.datum275.primeIdeal
  rw [row00001_keep_32092]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨32092, by decide⟩ (by decide)

/-- Retained 51866 maps to original 51875; CSR exponent 1. -/
theorem row00001_keep_51866 : FullData.keep ⟨51866, by decide⟩ = ⟨51875, by decide⟩ := by
  decide +kernel

/-- Original 51875: p = 638893, raw root = 94883, raw block offset 75. -/
theorem row00001_ordinaryPrime_51866 :
    K28OrdinaryPresentation.ordinaryPrime ⟨51866, by decide⟩ =
      Elkies28.K28Z004.datum458.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum458 ∈ Elkies28.K28C259.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨75, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum458 ∈ Elkies28.K28T00N032.rawData := by
    rw [Elkies28.K28T00N032.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum458 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum458 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z004.datum458 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨51866, by decide⟩) =
    Elkies28.K28Z004.datum458.primeIdeal
  rw [row00001_keep_51866]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨51875, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 2, in increasing retained order. -/
def row00002_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨0, by decide⟩
    originalColumn := ⟨0, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨4, by decide⟩
    originalColumn := ⟨4, by decide⟩
    exponent := (2 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨18, by decide⟩
    originalColumn := ⟨18, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨24, by decide⟩
    originalColumn := ⟨24, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨33, by decide⟩
    originalColumn := ⟨33, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨85, by decide⟩
    originalColumn := ⟨85, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨126, by decide⟩
    originalColumn := ⟨126, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨201, by decide⟩
    originalColumn := ⟨201, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨253, by decide⟩
    originalColumn := ⟨253, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨567, by decide⟩
    originalColumn := ⟨567, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨864, by decide⟩
    originalColumn := ⟨864, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6318, by decide⟩
    originalColumn := ⟨6318, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨15665, by decide⟩
    originalColumn := ⟨15665, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨56388, by decide⟩
    originalColumn := ⟨56406, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨63043, by decide⟩
    originalColumn := ⟨63083, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨70476, by decide⟩
    originalColumn := ⟨70561, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 0 maps to original 0; CSR exponent 1. -/
theorem row00002_keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem row00002_ordinaryPrime_00000 :
    K28OrdinaryPresentation.ordinaryPrime ⟨0, by decide⟩ =
      Elkies28.K28Special.column000.prime := by
  have hc : Elkies28.K28Special.column000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨0, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨0, by decide⟩) =
    Elkies28.K28Special.column000.prime
  rw [row00002_keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00002_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00002_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00002_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 4 maps to original 4; CSR exponent 2. -/
theorem row00002_keep_00004 : FullData.keep ⟨4, by decide⟩ = ⟨4, by decide⟩ := by
  decide +kernel

/-- Original 4: p = 3, raw root = special, raw block offset 4. -/
theorem row00002_ordinaryPrime_00004 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4, by decide⟩ =
      Elkies28.K28Special.column004.prime := by
  have hc : Elkies28.K28Special.column004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨4, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4, by decide⟩) =
    Elkies28.K28Special.column004.prime
  rw [row00002_keep_00004]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -2. -/
theorem row00002_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00002_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00002_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00002_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00002_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00002_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00002_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00002_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00002_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00002_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00002_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00002_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00002_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00002_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00002_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00002_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00002_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00002_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 18 maps to original 18; CSR exponent 1. -/
theorem row00002_keep_00018 : FullData.keep ⟨18, by decide⟩ = ⟨18, by decide⟩ := by
  decide +kernel

/-- Original 18: p = 41, raw root = 19, raw block offset 18. -/
theorem row00002_ordinaryPrime_00018 :
    K28OrdinaryPresentation.ordinaryPrime ⟨18, by decide⟩ =
      Elkies28.K28R000.datum003.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨18, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨18, by decide⟩) =
    Elkies28.K28R000.datum003.primeIdeal
  rw [row00002_keep_00018]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨18, by decide⟩ (by decide)

/-- Retained 24 maps to original 24; CSR exponent 1. -/
theorem row00002_keep_00024 : FullData.keep ⟨24, by decide⟩ = ⟨24, by decide⟩ := by
  decide +kernel

/-- Original 24: p = 59, raw root = 58, raw block offset 24. -/
theorem row00002_ordinaryPrime_00024 :
    K28OrdinaryPresentation.ordinaryPrime ⟨24, by decide⟩ =
      Elkies28.K28R000.datum009.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨24, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨24, by decide⟩) =
    Elkies28.K28R000.datum009.primeIdeal
  rw [row00002_keep_00024]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨24, by decide⟩ (by decide)

/-- Retained 33 maps to original 33; CSR exponent 1. -/
theorem row00002_keep_00033 : FullData.keep ⟨33, by decide⟩ = ⟨33, by decide⟩ := by
  decide +kernel

/-- Original 33: p = 107, raw root = 72, raw block offset 33. -/
theorem row00002_ordinaryPrime_00033 :
    K28OrdinaryPresentation.ordinaryPrime ⟨33, by decide⟩ =
      Elkies28.K28R000.datum018.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨33, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum018 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨33, by decide⟩) =
    Elkies28.K28R000.datum018.primeIdeal
  rw [row00002_keep_00033]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨33, by decide⟩ (by decide)

/-- Retained 85 maps to original 85; CSR exponent 1. -/
theorem row00002_keep_00085 : FullData.keep ⟨85, by decide⟩ = ⟨85, by decide⟩ := by
  decide +kernel

/-- Original 85: p = 409, raw root = 149, raw block offset 85. -/
theorem row00002_ordinaryPrime_00085 :
    K28OrdinaryPresentation.ordinaryPrime ⟨85, by decide⟩ =
      Elkies28.K28R000.datum070.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨85, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum070 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨85, by decide⟩) =
    Elkies28.K28R000.datum070.primeIdeal
  rw [row00002_keep_00085]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨85, by decide⟩ (by decide)

/-- Retained 126 maps to original 126; CSR exponent 1. -/
theorem row00002_keep_00126 : FullData.keep ⟨126, by decide⟩ = ⟨126, by decide⟩ := by
  decide +kernel

/-- Original 126: p = 641, raw root = 638, raw block offset 126. -/
theorem row00002_ordinaryPrime_00126 :
    K28OrdinaryPresentation.ordinaryPrime ⟨126, by decide⟩ =
      Elkies28.K28R000.datum111.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨126, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨126, by decide⟩) =
    Elkies28.K28R000.datum111.primeIdeal
  rw [row00002_keep_00126]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨126, by decide⟩ (by decide)

/-- Retained 201 maps to original 201; CSR exponent 1. -/
theorem row00002_keep_00201 : FullData.keep ⟨201, by decide⟩ = ⟨201, by decide⟩ := by
  decide +kernel

/-- Original 201: p = 1063, raw root = 314, raw block offset 1. -/
theorem row00002_ordinaryPrime_00201 :
    K28OrdinaryPresentation.ordinaryPrime ⟨201, by decide⟩ =
      Elkies28.K28R000.datum186.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum186 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum186 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum186 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum186 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum186 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨201, by decide⟩) =
    Elkies28.K28R000.datum186.primeIdeal
  rw [row00002_keep_00201]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨201, by decide⟩ (by decide)

/-- Retained 253 maps to original 253; CSR exponent 1. -/
theorem row00002_keep_00253 : FullData.keep ⟨253, by decide⟩ = ⟨253, by decide⟩ := by
  decide +kernel

/-- Original 253: p = 1459, raw root = 22, raw block offset 53. -/
theorem row00002_ordinaryPrime_00253 :
    K28OrdinaryPresentation.ordinaryPrime ⟨253, by decide⟩ =
      Elkies28.K28R001.datum038.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum038 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨53, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum038 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum038 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum038 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum038 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨253, by decide⟩) =
    Elkies28.K28R001.datum038.primeIdeal
  rw [row00002_keep_00253]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨253, by decide⟩ (by decide)

/-- Retained 567 maps to original 567; CSR exponent 1. -/
theorem row00002_keep_00567 : FullData.keep ⟨567, by decide⟩ = ⟨567, by decide⟩ := by
  decide +kernel

/-- Original 567: p = 4211, raw root = 2450, raw block offset 167. -/
theorem row00002_ordinaryPrime_00567 :
    K28OrdinaryPresentation.ordinaryPrime ⟨567, by decide⟩ =
      Elkies28.K28R002.datum152.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum152 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨167, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum152 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum152 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum152 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum152 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨567, by decide⟩) =
    Elkies28.K28R002.datum152.primeIdeal
  rw [row00002_keep_00567]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨567, by decide⟩ (by decide)

/-- Retained 864 maps to original 864; CSR exponent 1. -/
theorem row00002_keep_00864 : FullData.keep ⟨864, by decide⟩ = ⟨864, by decide⟩ := by
  decide +kernel

/-- Original 864: p = 6679, raw root = 5020, raw block offset 64. -/
theorem row00002_ordinaryPrime_00864 :
    K28OrdinaryPresentation.ordinaryPrime ⟨864, by decide⟩ =
      Elkies28.K28R004.datum049.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum049 ∈ Elkies28.K28C004.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨64, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum049 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum049 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum049 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R004.datum049 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨864, by decide⟩) =
    Elkies28.K28R004.datum049.primeIdeal
  rw [row00002_keep_00864]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨864, by decide⟩ (by decide)

/-- Retained 6318 maps to original 6318; CSR exponent 1. -/
theorem row00002_keep_06318 : FullData.keep ⟨6318, by decide⟩ = ⟨6318, by decide⟩ := by
  decide +kernel

/-- Original 6318: p = 63649, raw root = 58591, raw block offset 118. -/
theorem row00002_ordinaryPrime_06318 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6318, by decide⟩ =
      Elkies28.K28R031.datum101.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum101 ∈ Elkies28.K28C031.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨118, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum101 ∈ Elkies28.K28T00N003.rawData := by
    rw [Elkies28.K28T00N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (hc))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum101 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum101 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R031.datum101 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6318, by decide⟩) =
    Elkies28.K28R031.datum101.primeIdeal
  rw [row00002_keep_06318]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6318, by decide⟩ (by decide)

/-- Retained 15665 maps to original 15665; CSR exponent 1. -/
theorem row00002_keep_15665 : FullData.keep ⟨15665, by decide⟩ = ⟨15665, by decide⟩ := by
  decide +kernel

/-- Original 15665: p = 170669, raw root = 147221, raw block offset 65. -/
theorem row00002_ordinaryPrime_15665 :
    K28OrdinaryPresentation.ordinaryPrime ⟨15665, by decide⟩ =
      Elkies28.K28R078.datum048.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28C078.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨65, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28T00N009.rawData := by
    rw [Elkies28.K28T00N009.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R078.datum048 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨15665, by decide⟩) =
    Elkies28.K28R078.datum048.primeIdeal
  rw [row00002_keep_15665]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨15665, by decide⟩ (by decide)

/-- Retained 56388 maps to original 56406; CSR exponent 1. -/
theorem row00002_keep_56388 : FullData.keep ⟨56388, by decide⟩ = ⟨56406, by decide⟩ := by
  decide +kernel

/-- Original 56406: p = 700471, raw root = 609911, raw block offset 6. -/
theorem row00002_ordinaryPrime_56388 :
    K28OrdinaryPresentation.ordinaryPrime ⟨56388, by decide⟩ =
      Elkies28.K28Z008.datum989.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum989 ∈ Elkies28.K28C282.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum989 ∈ Elkies28.K28T00N035.rawData := by
    rw [Elkies28.K28T00N035.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum989 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum989 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum989 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨56388, by decide⟩) =
    Elkies28.K28Z008.datum989.primeIdeal
  rw [row00002_keep_56388]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨56406, by decide⟩ (by decide)

/-- Retained 63043 maps to original 63083; CSR exponent 1. -/
theorem row00002_keep_63043 : FullData.keep ⟨63043, by decide⟩ = ⟨63083, by decide⟩ := by
  decide +kernel

/-- Original 63083: p = 790693, raw root = 204244, raw block offset 83. -/
theorem row00002_ordinaryPrime_63043 :
    K28OrdinaryPresentation.ordinaryPrime ⟨63043, by decide⟩ =
      Elkies28.K28Z015.datum666.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum666 ∈ Elkies28.K28C315.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨83, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum666 ∈ Elkies28.K28T00N039.rawData := by
    rw [Elkies28.K28T00N039.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum666 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum666 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum666 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨63043, by decide⟩) =
    Elkies28.K28Z015.datum666.primeIdeal
  rw [row00002_keep_63043]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨63083, by decide⟩ (by decide)

/-- Retained 70476 maps to original 70561; CSR exponent 1. -/
theorem row00002_keep_70476 : FullData.keep ⟨70476, by decide⟩ = ⟨70561, by decide⟩ := by
  decide +kernel

/-- Original 70561: p = 891707, raw root = 791243, raw block offset 161. -/
theorem row00002_ordinaryPrime_70476 :
    K28OrdinaryPresentation.ordinaryPrime ⟨70476, by decide⟩ =
      Elkies28.K28Z023.datum144.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28C352.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨161, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28T00N044.rawData := by
    rw [Elkies28.K28T00N044.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28T01N005.rawData := by
    rw [Elkies28.K28T01N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum144 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h1))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨70476, by decide⟩) =
    Elkies28.K28Z023.datum144.primeIdeal
  rw [row00002_keep_70476]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨70561, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 3, in increasing retained order. -/
def row00003_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-9 : ℤ) },
  { retainedColumn := ⟨4, by decide⟩
    originalColumn := ⟨4, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨7, by decide⟩
    originalColumn := ⟨7, by decide⟩
    exponent := (2 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨34, by decide⟩
    originalColumn := ⟨34, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨68, by decide⟩
    originalColumn := ⟨68, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨70, by decide⟩
    originalColumn := ⟨70, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1146, by decide⟩
    originalColumn := ⟨1146, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2887, by decide⟩
    originalColumn := ⟨2887, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2898, by decide⟩
    originalColumn := ⟨2898, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨3440, by decide⟩
    originalColumn := ⟨3440, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨7785, by decide⟩
    originalColumn := ⟨7785, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨31292, by decide⟩
    originalColumn := ⟨31292, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨49631, by decide⟩
    originalColumn := ⟨49638, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨62554, by decide⟩
    originalColumn := ⟨62593, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨62711, by decide⟩
    originalColumn := ⟨62750, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -9. -/
theorem row00003_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00003_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00003_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 4 maps to original 4; CSR exponent 1. -/
theorem row00003_keep_00004 : FullData.keep ⟨4, by decide⟩ = ⟨4, by decide⟩ := by
  decide +kernel

/-- Original 4: p = 3, raw root = special, raw block offset 4. -/
theorem row00003_ordinaryPrime_00004 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4, by decide⟩ =
      Elkies28.K28Special.column004.prime := by
  have hc : Elkies28.K28Special.column004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨4, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4, by decide⟩) =
    Elkies28.K28Special.column004.prime
  rw [row00003_keep_00004]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00003_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00003_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00003_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 7 maps to original 7; CSR exponent 2. -/
theorem row00003_keep_00007 : FullData.keep ⟨7, by decide⟩ = ⟨7, by decide⟩ := by
  decide +kernel

/-- Original 7: p = 5, raw root = special, raw block offset 7. -/
theorem row00003_ordinaryPrime_00007 :
    K28OrdinaryPresentation.ordinaryPrime ⟨7, by decide⟩ =
      Elkies28.K28Special.column007.prime := by
  have hc : Elkies28.K28Special.column007 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨7, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column007 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column007 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column007 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column007 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨7, by decide⟩) =
    Elkies28.K28Special.column007.prime
  rw [row00003_keep_00007]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨7, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00003_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00003_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00003_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00003_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00003_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00003_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00003_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00003_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00003_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00003_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00003_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00003_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00003_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00003_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00003_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 34 maps to original 34; CSR exponent 1. -/
theorem row00003_keep_00034 : FullData.keep ⟨34, by decide⟩ = ⟨34, by decide⟩ := by
  decide +kernel

/-- Original 34: p = 109, raw root = 97, raw block offset 34. -/
theorem row00003_ordinaryPrime_00034 :
    K28OrdinaryPresentation.ordinaryPrime ⟨34, by decide⟩ =
      Elkies28.K28R000.datum019.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum019 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨34, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum019 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum019 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum019 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum019 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨34, by decide⟩) =
    Elkies28.K28R000.datum019.primeIdeal
  rw [row00003_keep_00034]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨34, by decide⟩ (by decide)

/-- Retained 68 maps to original 68; CSR exponent 1. -/
theorem row00003_keep_00068 : FullData.keep ⟨68, by decide⟩ = ⟨68, by decide⟩ := by
  decide +kernel

/-- Original 68: p = 311, raw root = 243, raw block offset 68. -/
theorem row00003_ordinaryPrime_00068 :
    K28OrdinaryPresentation.ordinaryPrime ⟨68, by decide⟩ =
      Elkies28.K28R000.datum053.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨68, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨68, by decide⟩) =
    Elkies28.K28R000.datum053.primeIdeal
  rw [row00003_keep_00068]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨68, by decide⟩ (by decide)

/-- Retained 70 maps to original 70; CSR exponent 1. -/
theorem row00003_keep_00070 : FullData.keep ⟨70, by decide⟩ = ⟨70, by decide⟩ := by
  decide +kernel

/-- Original 70: p = 331, raw root = 193, raw block offset 70. -/
theorem row00003_ordinaryPrime_00070 :
    K28OrdinaryPresentation.ordinaryPrime ⟨70, by decide⟩ =
      Elkies28.K28R000.datum055.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum055 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨70, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum055 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum055 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum055 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum055 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨70, by decide⟩) =
    Elkies28.K28R000.datum055.primeIdeal
  rw [row00003_keep_00070]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨70, by decide⟩ (by decide)

/-- Retained 1146 maps to original 1146; CSR exponent 1. -/
theorem row00003_keep_01146 : FullData.keep ⟨1146, by decide⟩ = ⟨1146, by decide⟩ := by
  decide +kernel

/-- Original 1146: p = 9349, raw root = 4521, raw block offset 146. -/
theorem row00003_ordinaryPrime_01146 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1146, by decide⟩ =
      Elkies28.K28R005.datum131.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum131 ∈ Elkies28.K28C005.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨146, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum131 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum131 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum131 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R005.datum131 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1146, by decide⟩) =
    Elkies28.K28R005.datum131.primeIdeal
  rw [row00003_keep_01146]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1146, by decide⟩ (by decide)

/-- Retained 2887 maps to original 2887; CSR exponent 1. -/
theorem row00003_keep_02887 : FullData.keep ⟨2887, by decide⟩ = ⟨2887, by decide⟩ := by
  decide +kernel

/-- Original 2887: p = 26501, raw root = 13302, raw block offset 87. -/
theorem row00003_ordinaryPrime_02887 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2887, by decide⟩ =
      Elkies28.K28R014.datum072.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum072 ∈ Elkies28.K28C014.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨87, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum072 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum072 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum072 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R014.datum072 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2887, by decide⟩) =
    Elkies28.K28R014.datum072.primeIdeal
  rw [row00003_keep_02887]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2887, by decide⟩ (by decide)

/-- Retained 2898 maps to original 2898; CSR exponent 1. -/
theorem row00003_keep_02898 : FullData.keep ⟨2898, by decide⟩ = ⟨2898, by decide⟩ := by
  decide +kernel

/-- Original 2898: p = 26641, raw root = 12665, raw block offset 98. -/
theorem row00003_ordinaryPrime_02898 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2898, by decide⟩ =
      Elkies28.K28R014.datum083.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum083 ∈ Elkies28.K28C014.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨98, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum083 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum083 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum083 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R014.datum083 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2898, by decide⟩) =
    Elkies28.K28R014.datum083.primeIdeal
  rw [row00003_keep_02898]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2898, by decide⟩ (by decide)

/-- Retained 3440 maps to original 3440; CSR exponent 1. -/
theorem row00003_keep_03440 : FullData.keep ⟨3440, by decide⟩ = ⟨3440, by decide⟩ := by
  decide +kernel

/-- Original 3440: p = 32507, raw root = 23880, raw block offset 40. -/
theorem row00003_ordinaryPrime_03440 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3440, by decide⟩ =
      Elkies28.K28R017.datum025.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum025 ∈ Elkies28.K28C017.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨40, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum025 ∈ Elkies28.K28T00N002.rawData := by
    rw [Elkies28.K28T00N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum025 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R017.datum025 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R017.datum025 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3440, by decide⟩) =
    Elkies28.K28R017.datum025.primeIdeal
  rw [row00003_keep_03440]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3440, by decide⟩ (by decide)

/-- Retained 7785 maps to original 7785; CSR exponent 1. -/
theorem row00003_keep_07785 : FullData.keep ⟨7785, by decide⟩ = ⟨7785, by decide⟩ := by
  decide +kernel

/-- Original 7785: p = 79147, raw root = 1789, raw block offset 185. -/
theorem row00003_ordinaryPrime_07785 :
    K28OrdinaryPresentation.ordinaryPrime ⟨7785, by decide⟩ =
      Elkies28.K28R038.datum168.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28C038.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨185, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28T00N004.rawData := by
    rw [Elkies28.K28T00N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R038.datum168 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨7785, by decide⟩) =
    Elkies28.K28R038.datum168.primeIdeal
  rw [row00003_keep_07785]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨7785, by decide⟩ (by decide)

/-- Retained 31292 maps to original 31292; CSR exponent 1. -/
theorem row00003_keep_31292 : FullData.keep ⟨31292, by decide⟩ = ⟨31292, by decide⟩ := by
  decide +kernel

/-- Original 31292: p = 367163, raw root = 39860, raw block offset 92. -/
theorem row00003_ordinaryPrime_31292 :
    K28OrdinaryPresentation.ordinaryPrime ⟨31292, by decide⟩ =
      Elkies28.K28Q034.datum275.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28C156.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨92, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28T00N019.rawData := by
    rw [Elkies28.K28T00N019.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q034.datum275 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨31292, by decide⟩) =
    Elkies28.K28Q034.datum275.primeIdeal
  rw [row00003_keep_31292]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨31292, by decide⟩ (by decide)

/-- Retained 49631 maps to original 49638; CSR exponent 1. -/
theorem row00003_keep_49631 : FullData.keep ⟨49631, by decide⟩ = ⟨49638, by decide⟩ := by
  decide +kernel

/-- Original 49638: p = 608527, raw root = 547731, raw block offset 38. -/
theorem row00003_ordinaryPrime_49631 :
    K28OrdinaryPresentation.ordinaryPrime ⟨49631, by decide⟩ =
      Elkies28.K28Z002.datum221.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum221 ∈ Elkies28.K28C248.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨38, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum221 ∈ Elkies28.K28T00N031.rawData := by
    rw [Elkies28.K28T00N031.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum221 ∈ Elkies28.K28T01N003.rawData := by
    rw [Elkies28.K28T01N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum221 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum221 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨49631, by decide⟩) =
    Elkies28.K28Z002.datum221.primeIdeal
  rw [row00003_keep_49631]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨49638, by decide⟩ (by decide)

/-- Retained 62554 maps to original 62593; CSR exponent 1. -/
theorem row00003_keep_62554 : FullData.keep ⟨62554, by decide⟩ = ⟨62593, by decide⟩ := by
  decide +kernel

/-- Original 62593: p = 784451, raw root = 290714, raw block offset 193. -/
theorem row00003_ordinaryPrime_62554 :
    K28OrdinaryPresentation.ordinaryPrime ⟨62554, by decide⟩ =
      Elkies28.K28Z015.datum176.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum176 ∈ Elkies28.K28C312.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨193, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum176 ∈ Elkies28.K28T00N039.rawData := by
    rw [Elkies28.K28T00N039.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum176 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum176 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum176 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨62554, by decide⟩) =
    Elkies28.K28Z015.datum176.primeIdeal
  rw [row00003_keep_62554]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨62593, by decide⟩ (by decide)

/-- Retained 62711 maps to original 62750; CSR exponent 1. -/
theorem row00003_keep_62711 : FullData.keep ⟨62711, by decide⟩ = ⟨62750, by decide⟩ := by
  decide +kernel

/-- Original 62750: p = 786151, raw root = 755903, raw block offset 150. -/
theorem row00003_ordinaryPrime_62711 :
    K28OrdinaryPresentation.ordinaryPrime ⟨62711, by decide⟩ =
      Elkies28.K28Z015.datum333.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28C313.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨150, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28T00N039.rawData := by
    rw [Elkies28.K28T00N039.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum333 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨62711, by decide⟩) =
    Elkies28.K28Z015.datum333.primeIdeal
  rw [row00003_keep_62711]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨62750, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 4, in increasing retained order. -/
def row00004_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨3, by decide⟩
    originalColumn := ⟨3, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨16, by decide⟩
    originalColumn := ⟨16, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨23, by decide⟩
    originalColumn := ⟨23, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨56, by decide⟩
    originalColumn := ⟨56, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨186, by decide⟩
    originalColumn := ⟨186, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨441, by decide⟩
    originalColumn := ⟨441, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨708, by decide⟩
    originalColumn := ⟨708, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨817, by decide⟩
    originalColumn := ⟨817, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨14499, by decide⟩
    originalColumn := ⟨14499, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨16985, by decide⟩
    originalColumn := ⟨16985, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨29583, by decide⟩
    originalColumn := ⟨29583, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨35427, by decide⟩
    originalColumn := ⟨35427, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨41761, by decide⟩
    originalColumn := ⟨41761, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨70608, by decide⟩
    originalColumn := ⟨70694, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00004_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00004_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00004_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 3 maps to original 3; CSR exponent 1. -/
theorem row00004_keep_00003 : FullData.keep ⟨3, by decide⟩ = ⟨3, by decide⟩ := by
  decide +kernel

/-- Original 3: p = 3, raw root = special, raw block offset 3. -/
theorem row00004_ordinaryPrime_00003 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3, by decide⟩ =
      Elkies28.K28Special.column003.prime := by
  have hc : Elkies28.K28Special.column003 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨3, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column003 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column003 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column003 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column003 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3, by decide⟩) =
    Elkies28.K28Special.column003.prime
  rw [row00004_keep_00003]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -2. -/
theorem row00004_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00004_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00004_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00004_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00004_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00004_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00004_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00004_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00004_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00004_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00004_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00004_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00004_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00004_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00004_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00004_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00004_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00004_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 16 maps to original 16; CSR exponent 1. -/
theorem row00004_keep_00016 : FullData.keep ⟨16, by decide⟩ = ⟨16, by decide⟩ := by
  decide +kernel

/-- Original 16: p = 31, raw root = 3, raw block offset 16. -/
theorem row00004_ordinaryPrime_00016 :
    K28OrdinaryPresentation.ordinaryPrime ⟨16, by decide⟩ =
      Elkies28.K28R000.datum001.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨16, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨16, by decide⟩) =
    Elkies28.K28R000.datum001.primeIdeal
  rw [row00004_keep_00016]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨16, by decide⟩ (by decide)

/-- Retained 23 maps to original 23; CSR exponent 1. -/
theorem row00004_keep_00023 : FullData.keep ⟨23, by decide⟩ = ⟨23, by decide⟩ := by
  decide +kernel

/-- Original 23: p = 59, raw root = 42, raw block offset 23. -/
theorem row00004_ordinaryPrime_00023 :
    K28OrdinaryPresentation.ordinaryPrime ⟨23, by decide⟩ =
      Elkies28.K28R000.datum008.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨23, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨23, by decide⟩) =
    Elkies28.K28R000.datum008.primeIdeal
  rw [row00004_keep_00023]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨23, by decide⟩ (by decide)

/-- Retained 56 maps to original 56; CSR exponent 1. -/
theorem row00004_keep_00056 : FullData.keep ⟨56, by decide⟩ = ⟨56, by decide⟩ := by
  decide +kernel

/-- Original 56: p = 251, raw root = 156, raw block offset 56. -/
theorem row00004_ordinaryPrime_00056 :
    K28OrdinaryPresentation.ordinaryPrime ⟨56, by decide⟩ =
      Elkies28.K28R000.datum041.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨56, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨56, by decide⟩) =
    Elkies28.K28R000.datum041.primeIdeal
  rw [row00004_keep_00056]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨56, by decide⟩ (by decide)

/-- Retained 186 maps to original 186; CSR exponent 1. -/
theorem row00004_keep_00186 : FullData.keep ⟨186, by decide⟩ = ⟨186, by decide⟩ := by
  decide +kernel

/-- Original 186: p = 997, raw root = 570, raw block offset 186. -/
theorem row00004_ordinaryPrime_00186 :
    K28OrdinaryPresentation.ordinaryPrime ⟨186, by decide⟩ =
      Elkies28.K28R000.datum171.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨186, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum171 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨186, by decide⟩) =
    Elkies28.K28R000.datum171.primeIdeal
  rw [row00004_keep_00186]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨186, by decide⟩ (by decide)

/-- Retained 441 maps to original 441; CSR exponent 1. -/
theorem row00004_keep_00441 : FullData.keep ⟨441, by decide⟩ = ⟨441, by decide⟩ := by
  decide +kernel

/-- Original 441: p = 3137, raw root = 920, raw block offset 41. -/
theorem row00004_ordinaryPrime_00441 :
    K28OrdinaryPresentation.ordinaryPrime ⟨441, by decide⟩ =
      Elkies28.K28R002.datum026.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨41, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum026 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨441, by decide⟩) =
    Elkies28.K28R002.datum026.primeIdeal
  rw [row00004_keep_00441]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨441, by decide⟩ (by decide)

/-- Retained 708 maps to original 708; CSR exponent 1. -/
theorem row00004_keep_00708 : FullData.keep ⟨708, by decide⟩ = ⟨708, by decide⟩ := by
  decide +kernel

/-- Original 708: p = 5443, raw root = 5120, raw block offset 108. -/
theorem row00004_ordinaryPrime_00708 :
    K28OrdinaryPresentation.ordinaryPrime ⟨708, by decide⟩ =
      Elkies28.K28R003.datum093.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum093 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨108, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum093 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum093 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum093 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum093 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨708, by decide⟩) =
    Elkies28.K28R003.datum093.primeIdeal
  rw [row00004_keep_00708]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨708, by decide⟩ (by decide)

/-- Retained 817 maps to original 817; CSR exponent 1. -/
theorem row00004_keep_00817 : FullData.keep ⟨817, by decide⟩ = ⟨817, by decide⟩ := by
  decide +kernel

/-- Original 817: p = 6317, raw root = 3261, raw block offset 17. -/
theorem row00004_ordinaryPrime_00817 :
    K28OrdinaryPresentation.ordinaryPrime ⟨817, by decide⟩ =
      Elkies28.K28R004.datum002.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum002 ∈ Elkies28.K28C004.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨17, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum002 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum002 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum002 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R004.datum002 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨817, by decide⟩) =
    Elkies28.K28R004.datum002.primeIdeal
  rw [row00004_keep_00817]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨817, by decide⟩ (by decide)

/-- Retained 14499 maps to original 14499; CSR exponent 1. -/
theorem row00004_keep_14499 : FullData.keep ⟨14499, by decide⟩ = ⟨14499, by decide⟩ := by
  decide +kernel

/-- Original 14499: p = 157217, raw root = 150594, raw block offset 99. -/
theorem row00004_ordinaryPrime_14499 :
    K28OrdinaryPresentation.ordinaryPrime ⟨14499, by decide⟩ =
      Elkies28.K28R072.datum082.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum082 ∈ Elkies28.K28C072.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨99, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum082 ∈ Elkies28.K28T00N009.rawData := by
    rw [Elkies28.K28T00N009.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum082 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum082 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R072.datum082 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨14499, by decide⟩) =
    Elkies28.K28R072.datum082.primeIdeal
  rw [row00004_keep_14499]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨14499, by decide⟩ (by decide)

/-- Retained 16985 maps to original 16985; CSR exponent 1. -/
theorem row00004_keep_16985 : FullData.keep ⟨16985, by decide⟩ = ⟨16985, by decide⟩ := by
  decide +kernel

/-- Original 16985: p = 186889, raw root = 92555, raw block offset 185. -/
theorem row00004_ordinaryPrime_16985 :
    K28OrdinaryPresentation.ordinaryPrime ⟨16985, by decide⟩ =
      Elkies28.K28R084.datum168.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum168 ∈ Elkies28.K28C084.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨185, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum168 ∈ Elkies28.K28T00N010.rawData := by
    rw [Elkies28.K28T00N010.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum168 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R084.datum168 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R084.datum168 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨16985, by decide⟩) =
    Elkies28.K28R084.datum168.primeIdeal
  rw [row00004_keep_16985]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨16985, by decide⟩ (by decide)

/-- Retained 29583 maps to original 29583; CSR exponent 1. -/
theorem row00004_keep_29583 : FullData.keep ⟨29583, by decide⟩ = ⟨29583, by decide⟩ := by
  decide +kernel

/-- Original 29583: p = 345379, raw root = 263641, raw block offset 183. -/
theorem row00004_ordinaryPrime_29583 :
    K28OrdinaryPresentation.ordinaryPrime ⟨29583, by decide⟩ =
      Elkies28.K28Q030.datum166.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28C147.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨183, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28T00N018.rawData := by
    rw [Elkies28.K28T00N018.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum166 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨29583, by decide⟩) =
    Elkies28.K28Q030.datum166.primeIdeal
  rw [row00004_keep_29583]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨29583, by decide⟩ (by decide)

/-- Retained 35427 maps to original 35427; CSR exponent 1. -/
theorem row00004_keep_35427 : FullData.keep ⟨35427, by decide⟩ = ⟨35427, by decide⟩ := by
  decide +kernel

/-- Original 35427: p = 421699, raw root = 390554, raw block offset 27. -/
theorem row00004_ordinaryPrime_35427 :
    K28OrdinaryPresentation.ordinaryPrime ⟨35427, by decide⟩ =
      Elkies28.K28Q045.datum010.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28C177.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨27, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28T00N022.rawData := by
    rw [Elkies28.K28T00N022.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨35427, by decide⟩) =
    Elkies28.K28Q045.datum010.primeIdeal
  rw [row00004_keep_35427]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨35427, by decide⟩ (by decide)

/-- Retained 41761 maps to original 41761; CSR exponent 1. -/
theorem row00004_keep_41761 : FullData.keep ⟨41761, by decide⟩ = ⟨41761, by decide⟩ := by
  decide +kernel

/-- Original 41761: p = 504523, raw root = 257693, raw block offset 161. -/
theorem row00004_ordinaryPrime_41761 :
    K28OrdinaryPresentation.ordinaryPrime ⟨41761, by decide⟩ =
      Elkies28.K28Q060.datum344.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum344 ∈ Elkies28.K28C208.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨161, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum344 ∈ Elkies28.K28T00N026.rawData := by
    rw [Elkies28.K28T00N026.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum344 ∈ Elkies28.K28T01N003.rawData := by
    rw [Elkies28.K28T01N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum344 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q060.datum344 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨41761, by decide⟩) =
    Elkies28.K28Q060.datum344.primeIdeal
  rw [row00004_keep_41761]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨41761, by decide⟩ (by decide)

/-- Retained 70608 maps to original 70694; CSR exponent 1. -/
theorem row00004_keep_70608 : FullData.keep ⟨70608, by decide⟩ = ⟨70694, by decide⟩ := by
  decide +kernel

/-- Original 70694: p = 893701, raw root = 858842, raw block offset 94. -/
theorem row00004_ordinaryPrime_70608 :
    K28OrdinaryPresentation.ordinaryPrime ⟨70608, by decide⟩ =
      Elkies28.K28Z023.datum277.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum277 ∈ Elkies28.K28C353.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨94, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum277 ∈ Elkies28.K28T00N044.rawData := by
    rw [Elkies28.K28T00N044.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum277 ∈ Elkies28.K28T01N005.rawData := by
    rw [Elkies28.K28T01N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum277 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z023.datum277 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h1))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨70608, by decide⟩) =
    Elkies28.K28Z023.datum277.primeIdeal
  rw [row00004_keep_70608]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨70694, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 5, in increasing retained order. -/
def row00005_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨0, by decide⟩
    originalColumn := ⟨0, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨3, by decide⟩
    originalColumn := ⟨3, by decide⟩
    exponent := (4 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨59, by decide⟩
    originalColumn := ⟨59, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨758, by decide⟩
    originalColumn := ⟨758, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨809, by decide⟩
    originalColumn := ⟨809, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1195, by decide⟩
    originalColumn := ⟨1195, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨8206, by decide⟩
    originalColumn := ⟨8206, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨8333, by decide⟩
    originalColumn := ⟨8333, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨8878, by decide⟩
    originalColumn := ⟨8878, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨19392, by decide⟩
    originalColumn := ⟨19392, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨24315, by decide⟩
    originalColumn := ⟨24315, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨46659, by decide⟩
    originalColumn := ⟨46663, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨64217, by decide⟩
    originalColumn := ⟨64264, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 0 maps to original 0; CSR exponent 1. -/
theorem row00005_keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem row00005_ordinaryPrime_00000 :
    K28OrdinaryPresentation.ordinaryPrime ⟨0, by decide⟩ =
      Elkies28.K28Special.column000.prime := by
  have hc : Elkies28.K28Special.column000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨0, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨0, by decide⟩) =
    Elkies28.K28Special.column000.prime
  rw [row00005_keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00005_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00005_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00005_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 3 maps to original 3; CSR exponent 4. -/
theorem row00005_keep_00003 : FullData.keep ⟨3, by decide⟩ = ⟨3, by decide⟩ := by
  decide +kernel

/-- Original 3: p = 3, raw root = special, raw block offset 3. -/
theorem row00005_ordinaryPrime_00003 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3, by decide⟩ =
      Elkies28.K28Special.column003.prime := by
  have hc : Elkies28.K28Special.column003 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨3, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column003 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column003 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column003 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column003 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3, by decide⟩) =
    Elkies28.K28Special.column003.prime
  rw [row00005_keep_00003]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -2. -/
theorem row00005_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00005_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00005_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00005_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00005_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00005_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00005_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00005_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00005_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00005_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00005_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00005_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00005_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00005_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00005_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00005_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00005_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00005_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 59 maps to original 59; CSR exponent 1. -/
theorem row00005_keep_00059 : FullData.keep ⟨59, by decide⟩ = ⟨59, by decide⟩ := by
  decide +kernel

/-- Original 59: p = 269, raw root = 2, raw block offset 59. -/
theorem row00005_ordinaryPrime_00059 :
    K28OrdinaryPresentation.ordinaryPrime ⟨59, by decide⟩ =
      Elkies28.K28R000.datum044.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨59, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨59, by decide⟩) =
    Elkies28.K28R000.datum044.primeIdeal
  rw [row00005_keep_00059]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨59, by decide⟩ (by decide)

/-- Retained 758 maps to original 758; CSR exponent 1. -/
theorem row00005_keep_00758 : FullData.keep ⟨758, by decide⟩ = ⟨758, by decide⟩ := by
  decide +kernel

/-- Original 758: p = 5881, raw root = 2319, raw block offset 158. -/
theorem row00005_ordinaryPrime_00758 :
    K28OrdinaryPresentation.ordinaryPrime ⟨758, by decide⟩ =
      Elkies28.K28R003.datum143.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum143 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨158, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum143 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum143 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum143 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum143 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨758, by decide⟩) =
    Elkies28.K28R003.datum143.primeIdeal
  rw [row00005_keep_00758]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨758, by decide⟩ (by decide)

/-- Retained 809 maps to original 809; CSR exponent 1. -/
theorem row00005_keep_00809 : FullData.keep ⟨809, by decide⟩ = ⟨809, by decide⟩ := by
  decide +kernel

/-- Original 809: p = 6287, raw root = 263, raw block offset 9. -/
theorem row00005_ordinaryPrime_00809 :
    K28OrdinaryPresentation.ordinaryPrime ⟨809, by decide⟩ =
      Elkies28.K28R003.datum194.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum194 ∈ Elkies28.K28C004.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum194 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum194 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum194 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum194 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨809, by decide⟩) =
    Elkies28.K28R003.datum194.primeIdeal
  rw [row00005_keep_00809]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨809, by decide⟩ (by decide)

/-- Retained 1195 maps to original 1195; CSR exponent 1. -/
theorem row00005_keep_01195 : FullData.keep ⟨1195, by decide⟩ = ⟨1195, by decide⟩ := by
  decide +kernel

/-- Original 1195: p = 9749, raw root = 5014, raw block offset 195. -/
theorem row00005_ordinaryPrime_01195 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1195, by decide⟩ =
      Elkies28.K28R005.datum180.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum180 ∈ Elkies28.K28C005.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨195, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum180 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum180 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum180 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R005.datum180 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1195, by decide⟩) =
    Elkies28.K28R005.datum180.primeIdeal
  rw [row00005_keep_01195]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1195, by decide⟩ (by decide)

/-- Retained 8206 maps to original 8206; CSR exponent 1. -/
theorem row00005_keep_08206 : FullData.keep ⟨8206, by decide⟩ = ⟨8206, by decide⟩ := by
  decide +kernel

/-- Original 8206: p = 83857, raw root = 42956, raw block offset 6. -/
theorem row00005_ordinaryPrime_08206 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8206, by decide⟩ =
      Elkies28.K28R040.datum189.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum189 ∈ Elkies28.K28C041.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum189 ∈ Elkies28.K28T00N005.rawData := by
    rw [Elkies28.K28T00N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum189 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R040.datum189 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R040.datum189 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8206, by decide⟩) =
    Elkies28.K28R040.datum189.primeIdeal
  rw [row00005_keep_08206]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8206, by decide⟩ (by decide)

/-- Retained 8333 maps to original 8333; CSR exponent 1. -/
theorem row00005_keep_08333 : FullData.keep ⟨8333, by decide⟩ = ⟨8333, by decide⟩ := by
  decide +kernel

/-- Original 8333: p = 85213, raw root = 63150, raw block offset 133. -/
theorem row00005_ordinaryPrime_08333 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8333, by decide⟩ =
      Elkies28.K28R041.datum116.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28C041.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨133, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28T00N005.rawData := by
    rw [Elkies28.K28T00N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum116 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8333, by decide⟩) =
    Elkies28.K28R041.datum116.primeIdeal
  rw [row00005_keep_08333]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8333, by decide⟩ (by decide)

/-- Retained 8878 maps to original 8878; CSR exponent 1. -/
theorem row00005_keep_08878 : FullData.keep ⟨8878, by decide⟩ = ⟨8878, by decide⟩ := by
  decide +kernel

/-- Original 8878: p = 91573, raw root = 17231, raw block offset 78. -/
theorem row00005_ordinaryPrime_08878 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8878, by decide⟩ =
      Elkies28.K28R044.datum061.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28C044.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨78, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28T00N005.rawData := by
    rw [Elkies28.K28T00N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum061 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8878, by decide⟩) =
    Elkies28.K28R044.datum061.primeIdeal
  rw [row00005_keep_08878]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8878, by decide⟩ (by decide)

/-- Retained 19392 maps to original 19392; CSR exponent 1. -/
theorem row00005_keep_19392 : FullData.keep ⟨19392, by decide⟩ = ⟨19392, by decide⟩ := by
  decide +kernel

/-- Original 19392: p = 217339, raw root = 165039, raw block offset 192. -/
theorem row00005_ordinaryPrime_19392 :
    K28OrdinaryPresentation.ordinaryPrime ⟨19392, by decide⟩ =
      Elkies28.K28Q004.datum375.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28C096.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨192, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28T00N012.rawData := by
    rw [Elkies28.K28T00N012.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q004.datum375 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨19392, by decide⟩) =
    Elkies28.K28Q004.datum375.primeIdeal
  rw [row00005_keep_19392]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨19392, by decide⟩ (by decide)

/-- Retained 24315 maps to original 24315; CSR exponent 1. -/
theorem row00005_keep_24315 : FullData.keep ⟨24315, by decide⟩ = ⟨24315, by decide⟩ := by
  decide +kernel

/-- Original 24315: p = 278491, raw root = 46501, raw block offset 115. -/
theorem row00005_ordinaryPrime_24315 :
    K28OrdinaryPresentation.ordinaryPrime ⟨24315, by decide⟩ =
      Elkies28.K28Q017.datum098.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28C121.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨115, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28T00N015.rawData := by
    rw [Elkies28.K28T00N015.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum098 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨24315, by decide⟩) =
    Elkies28.K28Q017.datum098.primeIdeal
  rw [row00005_keep_24315]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨24315, by decide⟩ (by decide)

/-- Retained 46659 maps to original 46663; CSR exponent 1. -/
theorem row00005_keep_46659 : FullData.keep ⟨46659, by decide⟩ = ⟨46663, by decide⟩ := by
  decide +kernel

/-- Original 46663: p = 569161, raw root = 497883, raw block offset 63. -/
theorem row00005_ordinaryPrime_46659 :
    K28OrdinaryPresentation.ordinaryPrime ⟨46659, by decide⟩ =
      Elkies28.K28Q073.datum046.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum046 ∈ Elkies28.K28C233.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨63, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum046 ∈ Elkies28.K28T00N029.rawData := by
    rw [Elkies28.K28T00N029.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum046 ∈ Elkies28.K28T01N003.rawData := by
    rw [Elkies28.K28T01N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum046 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q073.datum046 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨46659, by decide⟩) =
    Elkies28.K28Q073.datum046.primeIdeal
  rw [row00005_keep_46659]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨46663, by decide⟩ (by decide)

/-- Retained 64217 maps to original 64264; CSR exponent 1. -/
theorem row00005_keep_64217 : FullData.keep ⟨64217, by decide⟩ = ⟨64264, by decide⟩ := by
  decide +kernel

/-- Original 64264: p = 807011, raw root = 57988, raw block offset 64. -/
theorem row00005_ordinaryPrime_64217 :
    K28OrdinaryPresentation.ordinaryPrime ⟨64217, by decide⟩ =
      Elkies28.K28Z016.datum847.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28C321.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨64, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28T00N040.rawData := by
    rw [Elkies28.K28T00N040.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28T01N005.rawData := by
    rw [Elkies28.K28T01N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z016.datum847 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h1))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨64217, by decide⟩) =
    Elkies28.K28Z016.datum847.primeIdeal
  rw [row00005_keep_64217]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨64264, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 6, in increasing retained order. -/
def row00006_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨0, by decide⟩
    originalColumn := ⟨0, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨2, by decide⟩
    originalColumn := ⟨2, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨91, by decide⟩
    originalColumn := ⟨91, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨544, by decide⟩
    originalColumn := ⟨544, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨545, by decide⟩
    originalColumn := ⟨545, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨785, by decide⟩
    originalColumn := ⟨785, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨900, by decide⟩
    originalColumn := ⟨900, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1229, by decide⟩
    originalColumn := ⟨1229, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨3342, by decide⟩
    originalColumn := ⟨3342, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨3383, by decide⟩
    originalColumn := ⟨3383, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨23912, by decide⟩
    originalColumn := ⟨23912, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨38142, by decide⟩
    originalColumn := ⟨38142, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨69028, by decide⟩
    originalColumn := ⟨69106, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨91724, by decide⟩
    originalColumn := ⟨92020, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 0 maps to original 0; CSR exponent 1. -/
theorem row00006_keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem row00006_ordinaryPrime_00000 :
    K28OrdinaryPresentation.ordinaryPrime ⟨0, by decide⟩ =
      Elkies28.K28Special.column000.prime := by
  have hc : Elkies28.K28Special.column000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨0, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨0, by decide⟩) =
    Elkies28.K28Special.column000.prime
  rw [row00006_keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00006_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00006_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00006_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 2 maps to original 2; CSR exponent 1. -/
theorem row00006_keep_00002 : FullData.keep ⟨2, by decide⟩ = ⟨2, by decide⟩ := by
  decide +kernel

/-- Original 2: p = 3, raw root = special, raw block offset 2. -/
theorem row00006_ordinaryPrime_00002 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2, by decide⟩ =
      Elkies28.K28Special.column002.prime := by
  have hc : Elkies28.K28Special.column002 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨2, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column002 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column002 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column002 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column002 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2, by decide⟩) =
    Elkies28.K28Special.column002.prime
  rw [row00006_keep_00002]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00006_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00006_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00006_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00006_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00006_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00006_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00006_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00006_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00006_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00006_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00006_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00006_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00006_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00006_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00006_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00006_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00006_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00006_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 91 maps to original 91; CSR exponent 1. -/
theorem row00006_keep_00091 : FullData.keep ⟨91, by decide⟩ = ⟨91, by decide⟩ := by
  decide +kernel

/-- Original 91: p = 433, raw root = 316, raw block offset 91. -/
theorem row00006_ordinaryPrime_00091 :
    K28OrdinaryPresentation.ordinaryPrime ⟨91, by decide⟩ =
      Elkies28.K28R000.datum076.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨91, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum076 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨91, by decide⟩) =
    Elkies28.K28R000.datum076.primeIdeal
  rw [row00006_keep_00091]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨91, by decide⟩ (by decide)

/-- Retained 544 maps to original 544; CSR exponent 1. -/
theorem row00006_keep_00544 : FullData.keep ⟨544, by decide⟩ = ⟨544, by decide⟩ := by
  decide +kernel

/-- Original 544: p = 4021, raw root = 3058, raw block offset 144. -/
theorem row00006_ordinaryPrime_00544 :
    K28OrdinaryPresentation.ordinaryPrime ⟨544, by decide⟩ =
      Elkies28.K28R002.datum129.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum129 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨144, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum129 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum129 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum129 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum129 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨544, by decide⟩) =
    Elkies28.K28R002.datum129.primeIdeal
  rw [row00006_keep_00544]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨544, by decide⟩ (by decide)

/-- Retained 545 maps to original 545; CSR exponent 1. -/
theorem row00006_keep_00545 : FullData.keep ⟨545, by decide⟩ = ⟨545, by decide⟩ := by
  decide +kernel

/-- Original 545: p = 4027, raw root = 403, raw block offset 145. -/
theorem row00006_ordinaryPrime_00545 :
    K28OrdinaryPresentation.ordinaryPrime ⟨545, by decide⟩ =
      Elkies28.K28R002.datum130.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨145, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum130 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨545, by decide⟩) =
    Elkies28.K28R002.datum130.primeIdeal
  rw [row00006_keep_00545]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨545, by decide⟩ (by decide)

/-- Retained 785 maps to original 785; CSR exponent 1. -/
theorem row00006_keep_00785 : FullData.keep ⟨785, by decide⟩ = ⟨785, by decide⟩ := by
  decide +kernel

/-- Original 785: p = 6091, raw root = 866, raw block offset 185. -/
theorem row00006_ordinaryPrime_00785 :
    K28OrdinaryPresentation.ordinaryPrime ⟨785, by decide⟩ =
      Elkies28.K28R003.datum170.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum170 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨185, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum170 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum170 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum170 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum170 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨785, by decide⟩) =
    Elkies28.K28R003.datum170.primeIdeal
  rw [row00006_keep_00785]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨785, by decide⟩ (by decide)

/-- Retained 900 maps to original 900; CSR exponent 1. -/
theorem row00006_keep_00900 : FullData.keep ⟨900, by decide⟩ = ⟨900, by decide⟩ := by
  decide +kernel

/-- Original 900: p = 6947, raw root = 1656, raw block offset 100. -/
theorem row00006_ordinaryPrime_00900 :
    K28OrdinaryPresentation.ordinaryPrime ⟨900, by decide⟩ =
      Elkies28.K28R004.datum085.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum085 ∈ Elkies28.K28C004.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨100, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum085 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum085 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum085 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R004.datum085 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨900, by decide⟩) =
    Elkies28.K28R004.datum085.primeIdeal
  rw [row00006_keep_00900]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨900, by decide⟩ (by decide)

/-- Retained 1229 maps to original 1229; CSR exponent 1. -/
theorem row00006_keep_01229 : FullData.keep ⟨1229, by decide⟩ = ⟨1229, by decide⟩ := by
  decide +kernel

/-- Original 1229: p = 10103, raw root = 306, raw block offset 29. -/
theorem row00006_ordinaryPrime_01229 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1229, by decide⟩ =
      Elkies28.K28R006.datum014.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum014 ∈ Elkies28.K28C006.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨29, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum014 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum014 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum014 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R006.datum014 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1229, by decide⟩) =
    Elkies28.K28R006.datum014.primeIdeal
  rw [row00006_keep_01229]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1229, by decide⟩ (by decide)

/-- Retained 3342 maps to original 3342; CSR exponent 1. -/
theorem row00006_keep_03342 : FullData.keep ⟨3342, by decide⟩ = ⟨3342, by decide⟩ := by
  decide +kernel

/-- Original 3342: p = 31481, raw root = 24997, raw block offset 142. -/
theorem row00006_ordinaryPrime_03342 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3342, by decide⟩ =
      Elkies28.K28R016.datum127.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28C016.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨142, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28T00N002.rawData := by
    rw [Elkies28.K28T00N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum127 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3342, by decide⟩) =
    Elkies28.K28R016.datum127.primeIdeal
  rw [row00006_keep_03342]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3342, by decide⟩ (by decide)

/-- Retained 3383 maps to original 3383; CSR exponent 1. -/
theorem row00006_keep_03383 : FullData.keep ⟨3383, by decide⟩ = ⟨3383, by decide⟩ := by
  decide +kernel

/-- Original 3383: p = 31891, raw root = 14737, raw block offset 183. -/
theorem row00006_ordinaryPrime_03383 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3383, by decide⟩ =
      Elkies28.K28R016.datum168.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28C016.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨183, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28T00N002.rawData := by
    rw [Elkies28.K28T00N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R016.datum168 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3383, by decide⟩) =
    Elkies28.K28R016.datum168.primeIdeal
  rw [row00006_keep_03383]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3383, by decide⟩ (by decide)

/-- Retained 23912 maps to original 23912; CSR exponent 1. -/
theorem row00006_keep_23912 : FullData.keep ⟨23912, by decide⟩ = ⟨23912, by decide⟩ := by
  decide +kernel

/-- Original 23912: p = 273067, raw root = 109052, raw block offset 112. -/
theorem row00006_ordinaryPrime_23912 :
    K28OrdinaryPresentation.ordinaryPrime ⟨23912, by decide⟩ =
      Elkies28.K28Q016.datum095.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum095 ∈ Elkies28.K28C119.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨112, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum095 ∈ Elkies28.K28T00N014.rawData := by
    rw [Elkies28.K28T00N014.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (hc))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum095 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum095 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q016.datum095 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨23912, by decide⟩) =
    Elkies28.K28Q016.datum095.primeIdeal
  rw [row00006_keep_23912]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨23912, by decide⟩ (by decide)

/-- Retained 38142 maps to original 38142; CSR exponent 1. -/
theorem row00006_keep_38142 : FullData.keep ⟨38142, by decide⟩ = ⟨38142, by decide⟩ := by
  decide +kernel

/-- Original 38142: p = 456877, raw root = 412805, raw block offset 142. -/
theorem row00006_ordinaryPrime_38142 :
    K28OrdinaryPresentation.ordinaryPrime ⟨38142, by decide⟩ =
      Elkies28.K28Q051.datum325.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum325 ∈ Elkies28.K28C190.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨142, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum325 ∈ Elkies28.K28T00N023.rawData := by
    rw [Elkies28.K28T00N023.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum325 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum325 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q051.datum325 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨38142, by decide⟩) =
    Elkies28.K28Q051.datum325.primeIdeal
  rw [row00006_keep_38142]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨38142, by decide⟩ (by decide)

/-- Retained 69028 maps to original 69106; CSR exponent 1. -/
theorem row00006_keep_69028 : FullData.keep ⟨69028, by decide⟩ = ⟨69106, by decide⟩ := by
  decide +kernel

/-- Original 69106: p = 872203, raw root = 34052, raw block offset 106. -/
theorem row00006_ordinaryPrime_69028 :
    K28OrdinaryPresentation.ordinaryPrime ⟨69028, by decide⟩ =
      Elkies28.K28Z021.datum689.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28C345.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨106, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28T00N043.rawData := by
    rw [Elkies28.K28T00N043.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28T01N005.rawData := by
    rw [Elkies28.K28T01N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z021.datum689 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h1))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨69028, by decide⟩) =
    Elkies28.K28Z021.datum689.primeIdeal
  rw [row00006_keep_69028]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨69106, by decide⟩ (by decide)

/-- Retained 91724 maps to original 92020; CSR exponent 1. -/
theorem row00006_keep_91724 : FullData.keep ⟨91724, by decide⟩ = ⟨92020, by decide⟩ := by
  decide +kernel

/-- Original 92020: p = 1189339, raw root = 100871, raw block offset 20. -/
theorem row00006_ordinaryPrime_91724 :
    K28OrdinaryPresentation.ordinaryPrime ⟨91724, by decide⟩ =
      Elkies28.K28Z044.datum603.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28C460.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨20, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28T00N057.rawData := by
    rw [Elkies28.K28T00N057.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28T01N007.rawData := by
    rw [Elkies28.K28T01N007.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z044.datum603 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h1))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨91724, by decide⟩) =
    Elkies28.K28Z044.datum603.primeIdeal
  rw [row00006_keep_91724]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨92020, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 7, in increasing retained order. -/
def row00007_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-9 : ℤ) },
  { retainedColumn := ⟨4, by decide⟩
    originalColumn := ⟨4, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨16, by decide⟩
    originalColumn := ⟨16, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨29, by decide⟩
    originalColumn := ⟨29, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨156, by decide⟩
    originalColumn := ⟨156, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨462, by decide⟩
    originalColumn := ⟨462, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨637, by decide⟩
    originalColumn := ⟨637, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2679, by decide⟩
    originalColumn := ⟨2679, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2792, by decide⟩
    originalColumn := ⟨2792, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨4975, by decide⟩
    originalColumn := ⟨4975, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨7509, by decide⟩
    originalColumn := ⟨7509, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨12284, by decide⟩
    originalColumn := ⟨12284, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨15312, by decide⟩
    originalColumn := ⟨15312, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨35201, by decide⟩
    originalColumn := ⟨35201, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨61471, by decide⟩
    originalColumn := ⟨61507, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -9. -/
theorem row00007_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00007_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00007_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 4 maps to original 4; CSR exponent 1. -/
theorem row00007_keep_00004 : FullData.keep ⟨4, by decide⟩ = ⟨4, by decide⟩ := by
  decide +kernel

/-- Original 4: p = 3, raw root = special, raw block offset 4. -/
theorem row00007_ordinaryPrime_00004 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4, by decide⟩ =
      Elkies28.K28Special.column004.prime := by
  have hc : Elkies28.K28Special.column004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨4, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4, by decide⟩) =
    Elkies28.K28Special.column004.prime
  rw [row00007_keep_00004]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00007_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00007_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00007_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00007_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00007_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00007_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00007_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00007_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00007_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00007_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00007_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00007_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00007_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00007_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00007_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00007_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00007_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00007_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 16 maps to original 16; CSR exponent 1. -/
theorem row00007_keep_00016 : FullData.keep ⟨16, by decide⟩ = ⟨16, by decide⟩ := by
  decide +kernel

/-- Original 16: p = 31, raw root = 3, raw block offset 16. -/
theorem row00007_ordinaryPrime_00016 :
    K28OrdinaryPresentation.ordinaryPrime ⟨16, by decide⟩ =
      Elkies28.K28R000.datum001.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨16, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨16, by decide⟩) =
    Elkies28.K28R000.datum001.primeIdeal
  rw [row00007_keep_00016]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨16, by decide⟩ (by decide)

/-- Retained 29 maps to original 29; CSR exponent 1. -/
theorem row00007_keep_00029 : FullData.keep ⟨29, by decide⟩ = ⟨29, by decide⟩ := by
  decide +kernel

/-- Original 29: p = 101, raw root = 56, raw block offset 29. -/
theorem row00007_ordinaryPrime_00029 :
    K28OrdinaryPresentation.ordinaryPrime ⟨29, by decide⟩ =
      Elkies28.K28R000.datum014.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum014 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨29, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum014 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum014 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum014 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum014 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨29, by decide⟩) =
    Elkies28.K28R000.datum014.primeIdeal
  rw [row00007_keep_00029]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨29, by decide⟩ (by decide)

/-- Retained 156 maps to original 156; CSR exponent 1. -/
theorem row00007_keep_00156 : FullData.keep ⟨156, by decide⟩ = ⟨156, by decide⟩ := by
  decide +kernel

/-- Original 156: p = 809, raw root = 644, raw block offset 156. -/
theorem row00007_ordinaryPrime_00156 :
    K28OrdinaryPresentation.ordinaryPrime ⟨156, by decide⟩ =
      Elkies28.K28R000.datum141.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum141 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨156, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum141 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum141 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum141 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum141 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨156, by decide⟩) =
    Elkies28.K28R000.datum141.primeIdeal
  rw [row00007_keep_00156]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨156, by decide⟩ (by decide)

/-- Retained 462 maps to original 462; CSR exponent 1. -/
theorem row00007_keep_00462 : FullData.keep ⟨462, by decide⟩ = ⟨462, by decide⟩ := by
  decide +kernel

/-- Original 462: p = 3331, raw root = 1218, raw block offset 62. -/
theorem row00007_ordinaryPrime_00462 :
    K28OrdinaryPresentation.ordinaryPrime ⟨462, by decide⟩ =
      Elkies28.K28R002.datum047.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨62, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum047 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨462, by decide⟩) =
    Elkies28.K28R002.datum047.primeIdeal
  rw [row00007_keep_00462]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨462, by decide⟩ (by decide)

/-- Retained 637 maps to original 637; CSR exponent 1. -/
theorem row00007_keep_00637 : FullData.keep ⟨637, by decide⟩ = ⟨637, by decide⟩ := by
  decide +kernel

/-- Original 637: p = 4801, raw root = 3237, raw block offset 37. -/
theorem row00007_ordinaryPrime_00637 :
    K28OrdinaryPresentation.ordinaryPrime ⟨637, by decide⟩ =
      Elkies28.K28R003.datum022.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum022 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨37, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum022 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum022 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum022 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum022 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨637, by decide⟩) =
    Elkies28.K28R003.datum022.primeIdeal
  rw [row00007_keep_00637]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨637, by decide⟩ (by decide)

/-- Retained 2679 maps to original 2679; CSR exponent 1. -/
theorem row00007_keep_02679 : FullData.keep ⟨2679, by decide⟩ = ⟨2679, by decide⟩ := by
  decide +kernel

/-- Original 2679: p = 24097, raw root = 22852, raw block offset 79. -/
theorem row00007_ordinaryPrime_02679 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2679, by decide⟩ =
      Elkies28.K28R013.datum064.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum064 ∈ Elkies28.K28C013.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨79, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum064 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum064 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum064 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R013.datum064 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2679, by decide⟩) =
    Elkies28.K28R013.datum064.primeIdeal
  rw [row00007_keep_02679]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2679, by decide⟩ (by decide)

/-- Retained 2792 maps to original 2792; CSR exponent 1. -/
theorem row00007_keep_02792 : FullData.keep ⟨2792, by decide⟩ = ⟨2792, by decide⟩ := by
  decide +kernel

/-- Original 2792: p = 25409, raw root = 22554, raw block offset 192. -/
theorem row00007_ordinaryPrime_02792 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2792, by decide⟩ =
      Elkies28.K28R013.datum177.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum177 ∈ Elkies28.K28C013.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨192, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum177 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum177 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum177 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R013.datum177 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2792, by decide⟩) =
    Elkies28.K28R013.datum177.primeIdeal
  rw [row00007_keep_02792]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2792, by decide⟩ (by decide)

/-- Retained 4975 maps to original 4975; CSR exponent 1. -/
theorem row00007_keep_04975 : FullData.keep ⟨4975, by decide⟩ = ⟨4975, by decide⟩ := by
  decide +kernel

/-- Original 4975: p = 49171, raw root = 36291, raw block offset 175. -/
theorem row00007_ordinaryPrime_04975 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4975, by decide⟩ =
      Elkies28.K28R024.datum158.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum158 ∈ Elkies28.K28C024.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨175, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum158 ∈ Elkies28.K28T00N003.rawData := by
    rw [Elkies28.K28T00N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum158 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R024.datum158 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R024.datum158 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4975, by decide⟩) =
    Elkies28.K28R024.datum158.primeIdeal
  rw [row00007_keep_04975]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4975, by decide⟩ (by decide)

/-- Retained 7509 maps to original 7509; CSR exponent 1. -/
theorem row00007_keep_07509 : FullData.keep ⟨7509, by decide⟩ = ⟨7509, by decide⟩ := by
  decide +kernel

/-- Original 7509: p = 76163, raw root = 1170, raw block offset 109. -/
theorem row00007_ordinaryPrime_07509 :
    K28OrdinaryPresentation.ordinaryPrime ⟨7509, by decide⟩ =
      Elkies28.K28R037.datum092.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum092 ∈ Elkies28.K28C037.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨109, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum092 ∈ Elkies28.K28T00N004.rawData := by
    rw [Elkies28.K28T00N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum092 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R037.datum092 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R037.datum092 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨7509, by decide⟩) =
    Elkies28.K28R037.datum092.primeIdeal
  rw [row00007_keep_07509]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨7509, by decide⟩ (by decide)

/-- Retained 12284 maps to original 12284; CSR exponent 1. -/
theorem row00007_keep_12284 : FullData.keep ⟨12284, by decide⟩ = ⟨12284, by decide⟩ := by
  decide +kernel

/-- Original 12284: p = 131249, raw root = 19459, raw block offset 84. -/
theorem row00007_ordinaryPrime_12284 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12284, by decide⟩ =
      Elkies28.K28R061.datum067.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28C061.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨84, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28T00N007.rawData := by
    rw [Elkies28.K28T00N007.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R061.datum067 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12284, by decide⟩) =
    Elkies28.K28R061.datum067.primeIdeal
  rw [row00007_keep_12284]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12284, by decide⟩ (by decide)

/-- Retained 15312 maps to original 15312; CSR exponent 1. -/
theorem row00007_keep_15312 : FullData.keep ⟨15312, by decide⟩ = ⟨15312, by decide⟩ := by
  decide +kernel

/-- Original 15312: p = 166931, raw root = 116040, raw block offset 112. -/
theorem row00007_ordinaryPrime_15312 :
    K28OrdinaryPresentation.ordinaryPrime ⟨15312, by decide⟩ =
      Elkies28.K28R076.datum095.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum095 ∈ Elkies28.K28C076.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨112, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum095 ∈ Elkies28.K28T00N009.rawData := by
    rw [Elkies28.K28T00N009.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum095 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R076.datum095 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R076.datum095 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨15312, by decide⟩) =
    Elkies28.K28R076.datum095.primeIdeal
  rw [row00007_keep_15312]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨15312, by decide⟩ (by decide)

/-- Retained 35201 maps to original 35201; CSR exponent 1. -/
theorem row00007_keep_35201 : FullData.keep ⟨35201, by decide⟩ = ⟨35201, by decide⟩ := by
  decide +kernel

/-- Original 35201: p = 418657, raw root = 145621, raw block offset 1. -/
theorem row00007_ordinaryPrime_35201 :
    K28OrdinaryPresentation.ordinaryPrime ⟨35201, by decide⟩ =
      Elkies28.K28Q044.datum184.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum184 ∈ Elkies28.K28C176.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum184 ∈ Elkies28.K28T00N022.rawData := by
    rw [Elkies28.K28T00N022.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum184 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum184 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum184 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨35201, by decide⟩) =
    Elkies28.K28Q044.datum184.primeIdeal
  rw [row00007_keep_35201]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨35201, by decide⟩ (by decide)

/-- Retained 61471 maps to original 61507; CSR exponent 1. -/
theorem row00007_keep_61471 : FullData.keep ⟨61471, by decide⟩ = ⟨61507, by decide⟩ := by
  decide +kernel

/-- Original 61507: p = 770291, raw root = 752770, raw block offset 107. -/
theorem row00007_ordinaryPrime_61471 :
    K28OrdinaryPresentation.ordinaryPrime ⟨61471, by decide⟩ =
      Elkies28.K28Z014.datum090.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28C307.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨107, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28T00N038.rawData := by
    rw [Elkies28.K28T00N038.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z014.datum090 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨61471, by decide⟩) =
    Elkies28.K28Z014.datum090.primeIdeal
  rw [row00007_keep_61471]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨61507, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 8, in increasing retained order. -/
def row00008_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨5, by decide⟩
    originalColumn := ⟨5, by decide⟩
    exponent := (2 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨16, by decide⟩
    originalColumn := ⟨16, by decide⟩
    exponent := (2 : ℤ) },
  { retainedColumn := ⟨18, by decide⟩
    originalColumn := ⟨18, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨68, by decide⟩
    originalColumn := ⟨68, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨74, by decide⟩
    originalColumn := ⟨74, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨108, by decide⟩
    originalColumn := ⟨108, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨161, by decide⟩
    originalColumn := ⟨161, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨234, by decide⟩
    originalColumn := ⟨234, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1758, by decide⟩
    originalColumn := ⟨1758, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2956, by decide⟩
    originalColumn := ⟨2956, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨10560, by decide⟩
    originalColumn := ⟨10560, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨10782, by decide⟩
    originalColumn := ⟨10782, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨14080, by decide⟩
    originalColumn := ⟨14080, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨22457, by decide⟩
    originalColumn := ⟨22457, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨30822, by decide⟩
    originalColumn := ⟨30822, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00008_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00008_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00008_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 5 maps to original 5; CSR exponent 2. -/
theorem row00008_keep_00005 : FullData.keep ⟨5, by decide⟩ = ⟨5, by decide⟩ := by
  decide +kernel

/-- Original 5: p = 5, raw root = special, raw block offset 5. -/
theorem row00008_ordinaryPrime_00005 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5, by decide⟩ =
      Elkies28.K28Special.column005.prime := by
  have hc : Elkies28.K28Special.column005 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨5, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column005 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column005 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column005 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column005 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5, by decide⟩) =
    Elkies28.K28Special.column005.prime
  rw [row00008_keep_00005]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00008_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00008_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00008_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00008_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00008_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00008_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00008_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00008_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00008_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00008_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00008_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00008_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00008_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00008_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00008_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00008_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00008_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00008_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 16 maps to original 16; CSR exponent 2. -/
theorem row00008_keep_00016 : FullData.keep ⟨16, by decide⟩ = ⟨16, by decide⟩ := by
  decide +kernel

/-- Original 16: p = 31, raw root = 3, raw block offset 16. -/
theorem row00008_ordinaryPrime_00016 :
    K28OrdinaryPresentation.ordinaryPrime ⟨16, by decide⟩ =
      Elkies28.K28R000.datum001.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨16, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨16, by decide⟩) =
    Elkies28.K28R000.datum001.primeIdeal
  rw [row00008_keep_00016]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨16, by decide⟩ (by decide)

/-- Retained 18 maps to original 18; CSR exponent 1. -/
theorem row00008_keep_00018 : FullData.keep ⟨18, by decide⟩ = ⟨18, by decide⟩ := by
  decide +kernel

/-- Original 18: p = 41, raw root = 19, raw block offset 18. -/
theorem row00008_ordinaryPrime_00018 :
    K28OrdinaryPresentation.ordinaryPrime ⟨18, by decide⟩ =
      Elkies28.K28R000.datum003.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨18, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum003 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨18, by decide⟩) =
    Elkies28.K28R000.datum003.primeIdeal
  rw [row00008_keep_00018]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨18, by decide⟩ (by decide)

/-- Retained 68 maps to original 68; CSR exponent 1. -/
theorem row00008_keep_00068 : FullData.keep ⟨68, by decide⟩ = ⟨68, by decide⟩ := by
  decide +kernel

/-- Original 68: p = 311, raw root = 243, raw block offset 68. -/
theorem row00008_ordinaryPrime_00068 :
    K28OrdinaryPresentation.ordinaryPrime ⟨68, by decide⟩ =
      Elkies28.K28R000.datum053.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨68, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨68, by decide⟩) =
    Elkies28.K28R000.datum053.primeIdeal
  rw [row00008_keep_00068]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨68, by decide⟩ (by decide)

/-- Retained 74 maps to original 74; CSR exponent 1. -/
theorem row00008_keep_00074 : FullData.keep ⟨74, by decide⟩ = ⟨74, by decide⟩ := by
  decide +kernel

/-- Original 74: p = 347, raw root = 101, raw block offset 74. -/
theorem row00008_ordinaryPrime_00074 :
    K28OrdinaryPresentation.ordinaryPrime ⟨74, by decide⟩ =
      Elkies28.K28R000.datum059.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨74, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum059 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨74, by decide⟩) =
    Elkies28.K28R000.datum059.primeIdeal
  rw [row00008_keep_00074]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨74, by decide⟩ (by decide)

/-- Retained 108 maps to original 108; CSR exponent 1. -/
theorem row00008_keep_00108 : FullData.keep ⟨108, by decide⟩ = ⟨108, by decide⟩ := by
  decide +kernel

/-- Original 108: p = 557, raw root = 67, raw block offset 108. -/
theorem row00008_ordinaryPrime_00108 :
    K28OrdinaryPresentation.ordinaryPrime ⟨108, by decide⟩ =
      Elkies28.K28R000.datum093.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨108, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum093 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨108, by decide⟩) =
    Elkies28.K28R000.datum093.primeIdeal
  rw [row00008_keep_00108]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨108, by decide⟩ (by decide)

/-- Retained 161 maps to original 161; CSR exponent 1. -/
theorem row00008_keep_00161 : FullData.keep ⟨161, by decide⟩ = ⟨161, by decide⟩ := by
  decide +kernel

/-- Original 161: p = 827, raw root = 270, raw block offset 161. -/
theorem row00008_ordinaryPrime_00161 :
    K28OrdinaryPresentation.ordinaryPrime ⟨161, by decide⟩ =
      Elkies28.K28R000.datum146.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum146 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨161, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum146 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum146 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum146 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum146 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨161, by decide⟩) =
    Elkies28.K28R000.datum146.primeIdeal
  rw [row00008_keep_00161]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨161, by decide⟩ (by decide)

/-- Retained 234 maps to original 234; CSR exponent 1. -/
theorem row00008_keep_00234 : FullData.keep ⟨234, by decide⟩ = ⟨234, by decide⟩ := by
  decide +kernel

/-- Original 234: p = 1283, raw root = 334, raw block offset 34. -/
theorem row00008_ordinaryPrime_00234 :
    K28OrdinaryPresentation.ordinaryPrime ⟨234, by decide⟩ =
      Elkies28.K28R001.datum019.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨34, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum019 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨234, by decide⟩) =
    Elkies28.K28R001.datum019.primeIdeal
  rw [row00008_keep_00234]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨234, by decide⟩ (by decide)

/-- Retained 1758 maps to original 1758; CSR exponent 1. -/
theorem row00008_keep_01758 : FullData.keep ⟨1758, by decide⟩ = ⟨1758, by decide⟩ := by
  decide +kernel

/-- Original 1758: p = 14969, raw root = 10055, raw block offset 158. -/
theorem row00008_ordinaryPrime_01758 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1758, by decide⟩ =
      Elkies28.K28R008.datum143.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum143 ∈ Elkies28.K28C008.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨158, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum143 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum143 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum143 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum143 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1758, by decide⟩) =
    Elkies28.K28R008.datum143.primeIdeal
  rw [row00008_keep_01758]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1758, by decide⟩ (by decide)

/-- Retained 2956 maps to original 2956; CSR exponent 1. -/
theorem row00008_keep_02956 : FullData.keep ⟨2956, by decide⟩ = ⟨2956, by decide⟩ := by
  decide +kernel

/-- Original 2956: p = 27299, raw root = 11807, raw block offset 156. -/
theorem row00008_ordinaryPrime_02956 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2956, by decide⟩ =
      Elkies28.K28R014.datum141.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum141 ∈ Elkies28.K28C014.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨156, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum141 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum141 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R014.datum141 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R014.datum141 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2956, by decide⟩) =
    Elkies28.K28R014.datum141.primeIdeal
  rw [row00008_keep_02956]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2956, by decide⟩ (by decide)

/-- Retained 10560 maps to original 10560; CSR exponent 1. -/
theorem row00008_keep_10560 : FullData.keep ⟨10560, by decide⟩ = ⟨10560, by decide⟩ := by
  decide +kernel

/-- Original 10560: p = 111731, raw root = 58371, raw block offset 160. -/
theorem row00008_ordinaryPrime_10560 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10560, by decide⟩ =
      Elkies28.K28R052.datum143.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum143 ∈ Elkies28.K28C052.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨160, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum143 ∈ Elkies28.K28T00N006.rawData := by
    rw [Elkies28.K28T00N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum143 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R052.datum143 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R052.datum143 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10560, by decide⟩) =
    Elkies28.K28R052.datum143.primeIdeal
  rw [row00008_keep_10560]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10560, by decide⟩ (by decide)

/-- Retained 10782 maps to original 10782; CSR exponent 1. -/
theorem row00008_keep_10782 : FullData.keep ⟨10782, by decide⟩ = ⟨10782, by decide⟩ := by
  decide +kernel

/-- Original 10782: p = 114371, raw root = 104049, raw block offset 182. -/
theorem row00008_ordinaryPrime_10782 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10782, by decide⟩ =
      Elkies28.K28R053.datum165.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28C053.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨182, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28T00N006.rawData := by
    rw [Elkies28.K28T00N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum165 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10782, by decide⟩) =
    Elkies28.K28R053.datum165.primeIdeal
  rw [row00008_keep_10782]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10782, by decide⟩ (by decide)

/-- Retained 14080 maps to original 14080; CSR exponent 1. -/
theorem row00008_keep_14080 : FullData.keep ⟨14080, by decide⟩ = ⟨14080, by decide⟩ := by
  decide +kernel

/-- Original 14080: p = 151969, raw root = 147724, raw block offset 80. -/
theorem row00008_ordinaryPrime_14080 :
    K28OrdinaryPresentation.ordinaryPrime ⟨14080, by decide⟩ =
      Elkies28.K28R070.datum063.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum063 ∈ Elkies28.K28C070.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨80, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum063 ∈ Elkies28.K28T00N008.rawData := by
    rw [Elkies28.K28T00N008.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum063 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum063 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R070.datum063 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨14080, by decide⟩) =
    Elkies28.K28R070.datum063.primeIdeal
  rw [row00008_keep_14080]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨14080, by decide⟩ (by decide)

/-- Retained 22457 maps to original 22457; CSR exponent 1. -/
theorem row00008_keep_22457 : FullData.keep ⟨22457, by decide⟩ = ⟨22457, by decide⟩ := by
  decide +kernel

/-- Original 22457: p = 255133, raw root = 175792, raw block offset 57. -/
theorem row00008_ordinaryPrime_22457 :
    K28OrdinaryPresentation.ordinaryPrime ⟨22457, by decide⟩ =
      Elkies28.K28Q012.datum240.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum240 ∈ Elkies28.K28C112.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨57, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum240 ∈ Elkies28.K28T00N014.rawData := by
    rw [Elkies28.K28T00N014.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum240 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum240 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q012.datum240 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨22457, by decide⟩) =
    Elkies28.K28Q012.datum240.primeIdeal
  rw [row00008_keep_22457]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨22457, by decide⟩ (by decide)

/-- Retained 30822 maps to original 30822; CSR exponent 1. -/
theorem row00008_keep_30822 : FullData.keep ⟨30822, by decide⟩ = ⟨30822, by decide⟩ := by
  decide +kernel

/-- Original 30822: p = 361357, raw root = 145490, raw block offset 22. -/
theorem row00008_ordinaryPrime_30822 :
    K28OrdinaryPresentation.ordinaryPrime ⟨30822, by decide⟩ =
      Elkies28.K28Q033.datum205.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum205 ∈ Elkies28.K28C154.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨22, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum205 ∈ Elkies28.K28T00N019.rawData := by
    rw [Elkies28.K28T00N019.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum205 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum205 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum205 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨30822, by decide⟩) =
    Elkies28.K28Q033.datum205.primeIdeal
  rw [row00008_keep_30822]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨30822, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 9, in increasing retained order. -/
def row00009_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-9 : ℤ) },
  { retainedColumn := ⟨2, by decide⟩
    originalColumn := ⟨2, by decide⟩
    exponent := (2 : ℤ) },
  { retainedColumn := ⟨5, by decide⟩
    originalColumn := ⟨5, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨24, by decide⟩
    originalColumn := ⟨24, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨42, by decide⟩
    originalColumn := ⟨42, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨56, by decide⟩
    originalColumn := ⟨56, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨59, by decide⟩
    originalColumn := ⟨59, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨116, by decide⟩
    originalColumn := ⟨116, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨141, by decide⟩
    originalColumn := ⟨141, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨179, by decide⟩
    originalColumn := ⟨179, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨533, by decide⟩
    originalColumn := ⟨533, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨799, by decide⟩
    originalColumn := ⟨799, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1011, by decide⟩
    originalColumn := ⟨1011, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1227, by decide⟩
    originalColumn := ⟨1227, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2635, by decide⟩
    originalColumn := ⟨2635, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨8328, by decide⟩
    originalColumn := ⟨8328, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨10124, by decide⟩
    originalColumn := ⟨10124, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨33866, by decide⟩
    originalColumn := ⟨33866, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -9. -/
theorem row00009_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00009_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00009_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 2 maps to original 2; CSR exponent 2. -/
theorem row00009_keep_00002 : FullData.keep ⟨2, by decide⟩ = ⟨2, by decide⟩ := by
  decide +kernel

/-- Original 2: p = 3, raw root = special, raw block offset 2. -/
theorem row00009_ordinaryPrime_00002 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2, by decide⟩ =
      Elkies28.K28Special.column002.prime := by
  have hc : Elkies28.K28Special.column002 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨2, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column002 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column002 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column002 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column002 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2, by decide⟩) =
    Elkies28.K28Special.column002.prime
  rw [row00009_keep_00002]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2, by decide⟩ (by decide)

/-- Retained 5 maps to original 5; CSR exponent 1. -/
theorem row00009_keep_00005 : FullData.keep ⟨5, by decide⟩ = ⟨5, by decide⟩ := by
  decide +kernel

/-- Original 5: p = 5, raw root = special, raw block offset 5. -/
theorem row00009_ordinaryPrime_00005 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5, by decide⟩ =
      Elkies28.K28Special.column005.prime := by
  have hc : Elkies28.K28Special.column005 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨5, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column005 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column005 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column005 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column005 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5, by decide⟩) =
    Elkies28.K28Special.column005.prime
  rw [row00009_keep_00005]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00009_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00009_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00009_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00009_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00009_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00009_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00009_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00009_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00009_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00009_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00009_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00009_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00009_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00009_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00009_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00009_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00009_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00009_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 24 maps to original 24; CSR exponent 1. -/
theorem row00009_keep_00024 : FullData.keep ⟨24, by decide⟩ = ⟨24, by decide⟩ := by
  decide +kernel

/-- Original 24: p = 59, raw root = 58, raw block offset 24. -/
theorem row00009_ordinaryPrime_00024 :
    K28OrdinaryPresentation.ordinaryPrime ⟨24, by decide⟩ =
      Elkies28.K28R000.datum009.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨24, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨24, by decide⟩) =
    Elkies28.K28R000.datum009.primeIdeal
  rw [row00009_keep_00024]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨24, by decide⟩ (by decide)

/-- Retained 42 maps to original 42; CSR exponent 1. -/
theorem row00009_keep_00042 : FullData.keep ⟨42, by decide⟩ = ⟨42, by decide⟩ := by
  decide +kernel

/-- Original 42: p = 157, raw root = 93, raw block offset 42. -/
theorem row00009_ordinaryPrime_00042 :
    K28OrdinaryPresentation.ordinaryPrime ⟨42, by decide⟩ =
      Elkies28.K28R000.datum027.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨42, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨42, by decide⟩) =
    Elkies28.K28R000.datum027.primeIdeal
  rw [row00009_keep_00042]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨42, by decide⟩ (by decide)

/-- Retained 56 maps to original 56; CSR exponent 1. -/
theorem row00009_keep_00056 : FullData.keep ⟨56, by decide⟩ = ⟨56, by decide⟩ := by
  decide +kernel

/-- Original 56: p = 251, raw root = 156, raw block offset 56. -/
theorem row00009_ordinaryPrime_00056 :
    K28OrdinaryPresentation.ordinaryPrime ⟨56, by decide⟩ =
      Elkies28.K28R000.datum041.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨56, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum041 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨56, by decide⟩) =
    Elkies28.K28R000.datum041.primeIdeal
  rw [row00009_keep_00056]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨56, by decide⟩ (by decide)

/-- Retained 59 maps to original 59; CSR exponent 1. -/
theorem row00009_keep_00059 : FullData.keep ⟨59, by decide⟩ = ⟨59, by decide⟩ := by
  decide +kernel

/-- Original 59: p = 269, raw root = 2, raw block offset 59. -/
theorem row00009_ordinaryPrime_00059 :
    K28OrdinaryPresentation.ordinaryPrime ⟨59, by decide⟩ =
      Elkies28.K28R000.datum044.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨59, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum044 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨59, by decide⟩) =
    Elkies28.K28R000.datum044.primeIdeal
  rw [row00009_keep_00059]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨59, by decide⟩ (by decide)

/-- Retained 116 maps to original 116; CSR exponent 1. -/
theorem row00009_keep_00116 : FullData.keep ⟨116, by decide⟩ = ⟨116, by decide⟩ := by
  decide +kernel

/-- Original 116: p = 593, raw root = 256, raw block offset 116. -/
theorem row00009_ordinaryPrime_00116 :
    K28OrdinaryPresentation.ordinaryPrime ⟨116, by decide⟩ =
      Elkies28.K28R000.datum101.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum101 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨116, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum101 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum101 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum101 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum101 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨116, by decide⟩) =
    Elkies28.K28R000.datum101.primeIdeal
  rw [row00009_keep_00116]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨116, by decide⟩ (by decide)

/-- Retained 141 maps to original 141; CSR exponent 1. -/
theorem row00009_keep_00141 : FullData.keep ⟨141, by decide⟩ = ⟨141, by decide⟩ := by
  decide +kernel

/-- Original 141: p = 739, raw root = 578, raw block offset 141. -/
theorem row00009_ordinaryPrime_00141 :
    K28OrdinaryPresentation.ordinaryPrime ⟨141, by decide⟩ =
      Elkies28.K28R000.datum126.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum126 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨141, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum126 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum126 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum126 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum126 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨141, by decide⟩) =
    Elkies28.K28R000.datum126.primeIdeal
  rw [row00009_keep_00141]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨141, by decide⟩ (by decide)

/-- Retained 179 maps to original 179; CSR exponent 1. -/
theorem row00009_keep_00179 : FullData.keep ⟨179, by decide⟩ = ⟨179, by decide⟩ := by
  decide +kernel

/-- Original 179: p = 953, raw root = 950, raw block offset 179. -/
theorem row00009_ordinaryPrime_00179 :
    K28OrdinaryPresentation.ordinaryPrime ⟨179, by decide⟩ =
      Elkies28.K28R000.datum164.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨179, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum164 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨179, by decide⟩) =
    Elkies28.K28R000.datum164.primeIdeal
  rw [row00009_keep_00179]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨179, by decide⟩ (by decide)

/-- Retained 533 maps to original 533; CSR exponent 1. -/
theorem row00009_keep_00533 : FullData.keep ⟨533, by decide⟩ = ⟨533, by decide⟩ := by
  decide +kernel

/-- Original 533: p = 3931, raw root = 586, raw block offset 133. -/
theorem row00009_ordinaryPrime_00533 :
    K28OrdinaryPresentation.ordinaryPrime ⟨533, by decide⟩ =
      Elkies28.K28R002.datum118.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨133, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum118 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨533, by decide⟩) =
    Elkies28.K28R002.datum118.primeIdeal
  rw [row00009_keep_00533]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨533, by decide⟩ (by decide)

/-- Retained 799 maps to original 799; CSR exponent 1. -/
theorem row00009_keep_00799 : FullData.keep ⟨799, by decide⟩ = ⟨799, by decide⟩ := by
  decide +kernel

/-- Original 799: p = 6211, raw root = 4342, raw block offset 199. -/
theorem row00009_ordinaryPrime_00799 :
    K28OrdinaryPresentation.ordinaryPrime ⟨799, by decide⟩ =
      Elkies28.K28R003.datum184.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨199, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨799, by decide⟩) =
    Elkies28.K28R003.datum184.primeIdeal
  rw [row00009_keep_00799]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨799, by decide⟩ (by decide)

/-- Retained 1011 maps to original 1011; CSR exponent 1. -/
theorem row00009_keep_01011 : FullData.keep ⟨1011, by decide⟩ = ⟨1011, by decide⟩ := by
  decide +kernel

/-- Original 1011: p = 7919, raw root = 6402, raw block offset 11. -/
theorem row00009_ordinaryPrime_01011 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1011, by decide⟩ =
      Elkies28.K28R004.datum196.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum196 ∈ Elkies28.K28C005.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨11, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum196 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum196 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum196 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R004.datum196 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1011, by decide⟩) =
    Elkies28.K28R004.datum196.primeIdeal
  rw [row00009_keep_01011]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1011, by decide⟩ (by decide)

/-- Retained 1227 maps to original 1227; CSR exponent 1. -/
theorem row00009_keep_01227 : FullData.keep ⟨1227, by decide⟩ = ⟨1227, by decide⟩ := by
  decide +kernel

/-- Original 1227: p = 10079, raw root = 2551, raw block offset 27. -/
theorem row00009_ordinaryPrime_01227 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1227, by decide⟩ =
      Elkies28.K28R006.datum012.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum012 ∈ Elkies28.K28C006.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨27, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R006.datum012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1227, by decide⟩) =
    Elkies28.K28R006.datum012.primeIdeal
  rw [row00009_keep_01227]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1227, by decide⟩ (by decide)

/-- Retained 2635 maps to original 2635; CSR exponent 1. -/
theorem row00009_keep_02635 : FullData.keep ⟨2635, by decide⟩ = ⟨2635, by decide⟩ := by
  decide +kernel

/-- Original 2635: p = 23627, raw root = 21273, raw block offset 35. -/
theorem row00009_ordinaryPrime_02635 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2635, by decide⟩ =
      Elkies28.K28R013.datum020.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum020 ∈ Elkies28.K28C013.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨35, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum020 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum020 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R013.datum020 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R013.datum020 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2635, by decide⟩) =
    Elkies28.K28R013.datum020.primeIdeal
  rw [row00009_keep_02635]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2635, by decide⟩ (by decide)

/-- Retained 8328 maps to original 8328; CSR exponent 1. -/
theorem row00009_keep_08328 : FullData.keep ⟨8328, by decide⟩ = ⟨8328, by decide⟩ := by
  decide +kernel

/-- Original 8328: p = 85133, raw root = 44216, raw block offset 128. -/
theorem row00009_ordinaryPrime_08328 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8328, by decide⟩ =
      Elkies28.K28R041.datum111.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28C041.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨128, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28T00N005.rawData := by
    rw [Elkies28.K28T00N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R041.datum111 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8328, by decide⟩) =
    Elkies28.K28R041.datum111.primeIdeal
  rw [row00009_keep_08328]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8328, by decide⟩ (by decide)

/-- Retained 10124 maps to original 10124; CSR exponent 1. -/
theorem row00009_keep_10124 : FullData.keep ⟨10124, by decide⟩ = ⟨10124, by decide⟩ := by
  decide +kernel

/-- Original 10124: p = 106411, raw root = 57256, raw block offset 124. -/
theorem row00009_ordinaryPrime_10124 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10124, by decide⟩ =
      Elkies28.K28R050.datum107.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28C050.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨124, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28T00N006.rawData := by
    rw [Elkies28.K28T00N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R050.datum107 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10124, by decide⟩) =
    Elkies28.K28R050.datum107.primeIdeal
  rw [row00009_keep_10124]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10124, by decide⟩ (by decide)

/-- Retained 33866 maps to original 33866; CSR exponent 1. -/
theorem row00009_keep_33866 : FullData.keep ⟨33866, by decide⟩ = ⟨33866, by decide⟩ := by
  decide +kernel

/-- Original 33866: p = 401537, raw root = 92195, raw block offset 66. -/
theorem row00009_ordinaryPrime_33866 :
    K28OrdinaryPresentation.ordinaryPrime ⟨33866, by decide⟩ =
      Elkies28.K28Q041.datum049.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28C169.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨66, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28T00N021.rawData := by
    rw [Elkies28.K28T00N021.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum049 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨33866, by decide⟩) =
    Elkies28.K28Q041.datum049.primeIdeal
  rw [row00009_keep_33866]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨33866, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 10, in increasing retained order. -/
def row00010_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-8 : ℤ) },
  { retainedColumn := ⟨4, by decide⟩
    originalColumn := ⟨4, by decide⟩
    exponent := (2 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨14, by decide⟩
    originalColumn := ⟨14, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨38, by decide⟩
    originalColumn := ⟨38, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨41, by decide⟩
    originalColumn := ⟨41, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨71, by decide⟩
    originalColumn := ⟨71, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨343, by decide⟩
    originalColumn := ⟨343, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1987, by decide⟩
    originalColumn := ⟨1987, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2559, by decide⟩
    originalColumn := ⟨2559, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨8837, by decide⟩
    originalColumn := ⟨8837, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨13614, by decide⟩
    originalColumn := ⟨13614, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨17520, by decide⟩
    originalColumn := ⟨17520, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨44273, by decide⟩
    originalColumn := ⟨44274, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨51234, by decide⟩
    originalColumn := ⟨51243, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨86318, by decide⟩
    originalColumn := ⟨86542, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -8. -/
theorem row00010_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00010_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00010_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 4 maps to original 4; CSR exponent 2. -/
theorem row00010_keep_00004 : FullData.keep ⟨4, by decide⟩ = ⟨4, by decide⟩ := by
  decide +kernel

/-- Original 4: p = 3, raw root = special, raw block offset 4. -/
theorem row00010_ordinaryPrime_00004 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4, by decide⟩ =
      Elkies28.K28Special.column004.prime := by
  have hc : Elkies28.K28Special.column004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨4, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4, by decide⟩) =
    Elkies28.K28Special.column004.prime
  rw [row00010_keep_00004]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00010_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00010_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00010_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00010_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00010_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00010_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00010_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00010_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00010_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00010_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00010_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00010_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00010_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00010_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00010_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00010_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00010_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00010_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 14 maps to original 14; CSR exponent 1. -/
theorem row00010_keep_00014 : FullData.keep ⟨14, by decide⟩ = ⟨14, by decide⟩ := by
  decide +kernel

/-- Original 14: p = 19, raw root = special, raw block offset 14. -/
theorem row00010_ordinaryPrime_00014 :
    K28OrdinaryPresentation.ordinaryPrime ⟨14, by decide⟩ =
      Elkies28.K28Special.column014.prime := by
  have hc : Elkies28.K28Special.column014 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨14, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column014 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column014 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column014 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column014 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨14, by decide⟩) =
    Elkies28.K28Special.column014.prime
  rw [row00010_keep_00014]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨14, by decide⟩ (by decide)

/-- Retained 38 maps to original 38; CSR exponent 1. -/
theorem row00010_keep_00038 : FullData.keep ⟨38, by decide⟩ = ⟨38, by decide⟩ := by
  decide +kernel

/-- Original 38: p = 137, raw root = 49, raw block offset 38. -/
theorem row00010_ordinaryPrime_00038 :
    K28OrdinaryPresentation.ordinaryPrime ⟨38, by decide⟩ =
      Elkies28.K28R000.datum023.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨38, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum023 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨38, by decide⟩) =
    Elkies28.K28R000.datum023.primeIdeal
  rw [row00010_keep_00038]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨38, by decide⟩ (by decide)

/-- Retained 41 maps to original 41; CSR exponent 1. -/
theorem row00010_keep_00041 : FullData.keep ⟨41, by decide⟩ = ⟨41, by decide⟩ := by
  decide +kernel

/-- Original 41: p = 139, raw root = 48, raw block offset 41. -/
theorem row00010_ordinaryPrime_00041 :
    K28OrdinaryPresentation.ordinaryPrime ⟨41, by decide⟩ =
      Elkies28.K28R000.datum026.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨41, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum026 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨41, by decide⟩) =
    Elkies28.K28R000.datum026.primeIdeal
  rw [row00010_keep_00041]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨41, by decide⟩ (by decide)

/-- Retained 71 maps to original 71; CSR exponent 1. -/
theorem row00010_keep_00071 : FullData.keep ⟨71, by decide⟩ = ⟨71, by decide⟩ := by
  decide +kernel

/-- Original 71: p = 337, raw root = 98, raw block offset 71. -/
theorem row00010_ordinaryPrime_00071 :
    K28OrdinaryPresentation.ordinaryPrime ⟨71, by decide⟩ =
      Elkies28.K28R000.datum056.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨71, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum056 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨71, by decide⟩) =
    Elkies28.K28R000.datum056.primeIdeal
  rw [row00010_keep_00071]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨71, by decide⟩ (by decide)

/-- Retained 343 maps to original 343; CSR exponent 1. -/
theorem row00010_keep_00343 : FullData.keep ⟨343, by decide⟩ = ⟨343, by decide⟩ := by
  decide +kernel

/-- Original 343: p = 2293, raw root = 201, raw block offset 143. -/
theorem row00010_ordinaryPrime_00343 :
    K28OrdinaryPresentation.ordinaryPrime ⟨343, by decide⟩ =
      Elkies28.K28R001.datum128.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨143, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum128 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨343, by decide⟩) =
    Elkies28.K28R001.datum128.primeIdeal
  rw [row00010_keep_00343]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨343, by decide⟩ (by decide)

/-- Retained 1987 maps to original 1987; CSR exponent 1. -/
theorem row00010_keep_01987 : FullData.keep ⟨1987, by decide⟩ = ⟨1987, by decide⟩ := by
  decide +kernel

/-- Original 1987: p = 17291, raw root = 14432, raw block offset 187. -/
theorem row00010_ordinaryPrime_01987 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1987, by decide⟩ =
      Elkies28.K28R009.datum172.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum172 ∈ Elkies28.K28C009.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨187, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum172 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum172 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum172 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum172 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1987, by decide⟩) =
    Elkies28.K28R009.datum172.primeIdeal
  rw [row00010_keep_01987]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1987, by decide⟩ (by decide)

/-- Retained 2559 maps to original 2559; CSR exponent 1. -/
theorem row00010_keep_02559 : FullData.keep ⟨2559, by decide⟩ = ⟨2559, by decide⟩ := by
  decide +kernel

/-- Original 2559: p = 22921, raw root = 7942, raw block offset 159. -/
theorem row00010_ordinaryPrime_02559 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2559, by decide⟩ =
      Elkies28.K28R012.datum144.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum144 ∈ Elkies28.K28C012.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨159, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum144 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum144 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R012.datum144 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R012.datum144 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2559, by decide⟩) =
    Elkies28.K28R012.datum144.primeIdeal
  rw [row00010_keep_02559]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2559, by decide⟩ (by decide)

/-- Retained 8837 maps to original 8837; CSR exponent 1. -/
theorem row00010_keep_08837 : FullData.keep ⟨8837, by decide⟩ = ⟨8837, by decide⟩ := by
  decide +kernel

/-- Original 8837: p = 91121, raw root = 32474, raw block offset 37. -/
theorem row00010_ordinaryPrime_08837 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8837, by decide⟩ =
      Elkies28.K28R044.datum020.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum020 ∈ Elkies28.K28C044.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨37, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum020 ∈ Elkies28.K28T00N005.rawData := by
    rw [Elkies28.K28T00N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum020 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum020 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R044.datum020 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8837, by decide⟩) =
    Elkies28.K28R044.datum020.primeIdeal
  rw [row00010_keep_08837]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8837, by decide⟩ (by decide)

/-- Retained 13614 maps to original 13614; CSR exponent 1. -/
theorem row00010_keep_13614 : FullData.keep ⟨13614, by decide⟩ = ⟨13614, by decide⟩ := by
  decide +kernel

/-- Original 13614: p = 146891, raw root = 31216, raw block offset 14. -/
theorem row00010_ordinaryPrime_13614 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13614, by decide⟩ =
      Elkies28.K28R067.datum197.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum197 ∈ Elkies28.K28C068.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨14, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum197 ∈ Elkies28.K28T00N008.rawData := by
    rw [Elkies28.K28T00N008.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum197 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R067.datum197 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R067.datum197 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13614, by decide⟩) =
    Elkies28.K28R067.datum197.primeIdeal
  rw [row00010_keep_13614]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13614, by decide⟩ (by decide)

/-- Retained 17520 maps to original 17520; CSR exponent 1. -/
theorem row00010_keep_17520 : FullData.keep ⟨17520, by decide⟩ = ⟨17520, by decide⟩ := by
  decide +kernel

/-- Original 17520: p = 193793, raw root = 154950, raw block offset 120. -/
theorem row00010_ordinaryPrime_17520 :
    K28OrdinaryPresentation.ordinaryPrime ⟨17520, by decide⟩ =
      Elkies28.K28Q000.datum103.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum103 ∈ Elkies28.K28C087.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨120, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum103 ∈ Elkies28.K28T00N010.rawData := by
    rw [Elkies28.K28T00N010.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (hc))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum103 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum103 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q000.datum103 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨17520, by decide⟩) =
    Elkies28.K28Q000.datum103.primeIdeal
  rw [row00010_keep_17520]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨17520, by decide⟩ (by decide)

/-- Retained 44273 maps to original 44274; CSR exponent 1. -/
theorem row00010_keep_44273 : FullData.keep ⟨44273, by decide⟩ = ⟨44274, by decide⟩ := by
  decide +kernel

/-- Original 44274: p = 537169, raw root = 368349, raw block offset 74. -/
theorem row00010_ordinaryPrime_44273 :
    K28OrdinaryPresentation.ordinaryPrime ⟨44273, by decide⟩ =
      Elkies28.K28Q067.datum057.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28C221.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨74, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28T00N027.rawData := by
    rw [Elkies28.K28T00N027.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28T01N003.rawData := by
    rw [Elkies28.K28T01N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum057 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨44273, by decide⟩) =
    Elkies28.K28Q067.datum057.primeIdeal
  rw [row00010_keep_44273]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨44274, by decide⟩ (by decide)

/-- Retained 51234 maps to original 51243; CSR exponent 1. -/
theorem row00010_keep_51234 : FullData.keep ⟨51234, by decide⟩ = ⟨51243, by decide⟩ := by
  decide +kernel

/-- Original 51243: p = 630493, raw root = 548930, raw block offset 43. -/
theorem row00010_ordinaryPrime_51234 :
    K28OrdinaryPresentation.ordinaryPrime ⟨51234, by decide⟩ =
      Elkies28.K28Z003.datum826.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28C256.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨43, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28T00N032.rawData := by
    rw [Elkies28.K28T00N032.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum826 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨51234, by decide⟩) =
    Elkies28.K28Z003.datum826.primeIdeal
  rw [row00010_keep_51234]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨51243, by decide⟩ (by decide)

/-- Retained 86318 maps to original 86542; CSR exponent 1. -/
theorem row00010_keep_86318 : FullData.keep ⟨86318, by decide⟩ = ⟨86542, by decide⟩ := by
  decide +kernel

/-- Original 86542: p = 1111787, raw root = 1038241, raw block offset 142. -/
theorem row00010_ordinaryPrime_86318 :
    K28OrdinaryPresentation.ordinaryPrime ⟨86318, by decide⟩ =
      Elkies28.K28Z039.datum125.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28C432.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨142, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28T00N054.rawData := by
    rw [Elkies28.K28T00N054.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28T01N006.rawData := by
    rw [Elkies28.K28T01N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum125 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h1)))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨86318, by decide⟩) =
    Elkies28.K28Z039.datum125.primeIdeal
  rw [row00010_keep_86318]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨86542, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 11, in increasing retained order. -/
def row00011_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-9 : ℤ) },
  { retainedColumn := ⟨3, by decide⟩
    originalColumn := ⟨3, by decide⟩
    exponent := (2 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨16, by decide⟩
    originalColumn := ⟨16, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨25, by decide⟩
    originalColumn := ⟨25, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨54, by decide⟩
    originalColumn := ⟨54, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨581, by decide⟩
    originalColumn := ⟨581, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨653, by decide⟩
    originalColumn := ⟨653, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨735, by decide⟩
    originalColumn := ⟨735, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1315, by decide⟩
    originalColumn := ⟨1315, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨5540, by decide⟩
    originalColumn := ⟨5540, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨10363, by decide⟩
    originalColumn := ⟨10363, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨28379, by decide⟩
    originalColumn := ⟨28379, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨31595, by decide⟩
    originalColumn := ⟨31595, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨45910, by decide⟩
    originalColumn := ⟨45914, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨59556, by decide⟩
    originalColumn := ⟨59585, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -9. -/
theorem row00011_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00011_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00011_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 3 maps to original 3; CSR exponent 2. -/
theorem row00011_keep_00003 : FullData.keep ⟨3, by decide⟩ = ⟨3, by decide⟩ := by
  decide +kernel

/-- Original 3: p = 3, raw root = special, raw block offset 3. -/
theorem row00011_ordinaryPrime_00003 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3, by decide⟩ =
      Elkies28.K28Special.column003.prime := by
  have hc : Elkies28.K28Special.column003 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨3, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column003 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column003 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column003 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column003 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3, by decide⟩) =
    Elkies28.K28Special.column003.prime
  rw [row00011_keep_00003]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00011_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00011_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00011_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00011_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00011_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00011_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00011_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00011_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00011_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00011_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00011_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00011_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00011_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00011_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00011_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00011_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00011_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00011_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 16 maps to original 16; CSR exponent 1. -/
theorem row00011_keep_00016 : FullData.keep ⟨16, by decide⟩ = ⟨16, by decide⟩ := by
  decide +kernel

/-- Original 16: p = 31, raw root = 3, raw block offset 16. -/
theorem row00011_ordinaryPrime_00016 :
    K28OrdinaryPresentation.ordinaryPrime ⟨16, by decide⟩ =
      Elkies28.K28R000.datum001.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨16, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨16, by decide⟩) =
    Elkies28.K28R000.datum001.primeIdeal
  rw [row00011_keep_00016]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨16, by decide⟩ (by decide)

/-- Retained 25 maps to original 25; CSR exponent 1. -/
theorem row00011_keep_00025 : FullData.keep ⟨25, by decide⟩ = ⟨25, by decide⟩ := by
  decide +kernel

/-- Original 25: p = 67, raw root = 51, raw block offset 25. -/
theorem row00011_ordinaryPrime_00025 :
    K28OrdinaryPresentation.ordinaryPrime ⟨25, by decide⟩ =
      Elkies28.K28R000.datum010.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨25, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨25, by decide⟩) =
    Elkies28.K28R000.datum010.primeIdeal
  rw [row00011_keep_00025]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨25, by decide⟩ (by decide)

/-- Retained 54 maps to original 54; CSR exponent 1. -/
theorem row00011_keep_00054 : FullData.keep ⟨54, by decide⟩ = ⟨54, by decide⟩ := by
  decide +kernel

/-- Original 54: p = 251, raw root = 23, raw block offset 54. -/
theorem row00011_ordinaryPrime_00054 :
    K28OrdinaryPresentation.ordinaryPrime ⟨54, by decide⟩ =
      Elkies28.K28R000.datum039.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨54, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum039 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨54, by decide⟩) =
    Elkies28.K28R000.datum039.primeIdeal
  rw [row00011_keep_00054]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨54, by decide⟩ (by decide)

/-- Retained 581 maps to original 581; CSR exponent 1. -/
theorem row00011_keep_00581 : FullData.keep ⟨581, by decide⟩ = ⟨581, by decide⟩ := by
  decide +kernel

/-- Original 581: p = 4339, raw root = 1166, raw block offset 181. -/
theorem row00011_ordinaryPrime_00581 :
    K28OrdinaryPresentation.ordinaryPrime ⟨581, by decide⟩ =
      Elkies28.K28R002.datum166.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum166 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨181, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum166 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum166 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum166 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum166 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨581, by decide⟩) =
    Elkies28.K28R002.datum166.primeIdeal
  rw [row00011_keep_00581]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨581, by decide⟩ (by decide)

/-- Retained 653 maps to original 653; CSR exponent 1. -/
theorem row00011_keep_00653 : FullData.keep ⟨653, by decide⟩ = ⟨653, by decide⟩ := by
  decide +kernel

/-- Original 653: p = 4969, raw root = 2262, raw block offset 53. -/
theorem row00011_ordinaryPrime_00653 :
    K28OrdinaryPresentation.ordinaryPrime ⟨653, by decide⟩ =
      Elkies28.K28R003.datum038.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum038 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨53, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum038 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum038 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum038 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum038 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨653, by decide⟩) =
    Elkies28.K28R003.datum038.primeIdeal
  rw [row00011_keep_00653]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨653, by decide⟩ (by decide)

/-- Retained 735 maps to original 735; CSR exponent 1. -/
theorem row00011_keep_00735 : FullData.keep ⟨735, by decide⟩ = ⟨735, by decide⟩ := by
  decide +kernel

/-- Original 735: p = 5749, raw root = 2708, raw block offset 135. -/
theorem row00011_ordinaryPrime_00735 :
    K28OrdinaryPresentation.ordinaryPrime ⟨735, by decide⟩ =
      Elkies28.K28R003.datum120.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum120 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨135, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum120 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum120 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum120 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum120 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨735, by decide⟩) =
    Elkies28.K28R003.datum120.primeIdeal
  rw [row00011_keep_00735]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨735, by decide⟩ (by decide)

/-- Retained 1315 maps to original 1315; CSR exponent 1. -/
theorem row00011_keep_01315 : FullData.keep ⟨1315, by decide⟩ = ⟨1315, by decide⟩ := by
  decide +kernel

/-- Original 1315: p = 11003, raw root = 786, raw block offset 115. -/
theorem row00011_ordinaryPrime_01315 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1315, by decide⟩ =
      Elkies28.K28R006.datum100.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum100 ∈ Elkies28.K28C006.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨115, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum100 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum100 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R006.datum100 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R006.datum100 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1315, by decide⟩) =
    Elkies28.K28R006.datum100.primeIdeal
  rw [row00011_keep_01315]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1315, by decide⟩ (by decide)

/-- Retained 5540 maps to original 5540; CSR exponent 1. -/
theorem row00011_keep_05540 : FullData.keep ⟨5540, by decide⟩ = ⟨5540, by decide⟩ := by
  decide +kernel

/-- Original 5540: p = 55249, raw root = 6149, raw block offset 140. -/
theorem row00011_ordinaryPrime_05540 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5540, by decide⟩ =
      Elkies28.K28R027.datum123.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28C027.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨140, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28T00N003.rawData := by
    rw [Elkies28.K28T00N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R027.datum123 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5540, by decide⟩) =
    Elkies28.K28R027.datum123.primeIdeal
  rw [row00011_keep_05540]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5540, by decide⟩ (by decide)

/-- Retained 10363 maps to original 10363; CSR exponent 1. -/
theorem row00011_keep_10363 : FullData.keep ⟨10363, by decide⟩ = ⟨10363, by decide⟩ := by
  decide +kernel

/-- Original 10363: p = 109357, raw root = 92926, raw block offset 163. -/
theorem row00011_ordinaryPrime_10363 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10363, by decide⟩ =
      Elkies28.K28R051.datum146.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum146 ∈ Elkies28.K28C051.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨163, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum146 ∈ Elkies28.K28T00N006.rawData := by
    rw [Elkies28.K28T00N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum146 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R051.datum146 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R051.datum146 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10363, by decide⟩) =
    Elkies28.K28R051.datum146.primeIdeal
  rw [row00011_keep_10363]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10363, by decide⟩ (by decide)

/-- Retained 28379 maps to original 28379; CSR exponent 1. -/
theorem row00011_keep_28379 : FullData.keep ⟨28379, by decide⟩ = ⟨28379, by decide⟩ := by
  decide +kernel

/-- Original 28379: p = 329431, raw root = 308659, raw block offset 179. -/
theorem row00011_ordinaryPrime_28379 :
    K28OrdinaryPresentation.ordinaryPrime ⟨28379, by decide⟩ =
      Elkies28.K28Q027.datum162.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28C141.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨179, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28T00N017.rawData := by
    rw [Elkies28.K28T00N017.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q027.datum162 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨28379, by decide⟩) =
    Elkies28.K28Q027.datum162.primeIdeal
  rw [row00011_keep_28379]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨28379, by decide⟩ (by decide)

/-- Retained 31595 maps to original 31595; CSR exponent 1. -/
theorem row00011_keep_31595 : FullData.keep ⟨31595, by decide⟩ = ⟨31595, by decide⟩ := by
  decide +kernel

/-- Original 31595: p = 371453, raw root = 257301, raw block offset 195. -/
theorem row00011_ordinaryPrime_31595 :
    K28OrdinaryPresentation.ordinaryPrime ⟨31595, by decide⟩ =
      Elkies28.K28Q035.datum178.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28C157.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨195, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28T00N019.rawData := by
    rw [Elkies28.K28T00N019.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q035.datum178 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨31595, by decide⟩) =
    Elkies28.K28Q035.datum178.primeIdeal
  rw [row00011_keep_31595]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨31595, by decide⟩ (by decide)

/-- Retained 45910 maps to original 45914; CSR exponent 1. -/
theorem row00011_keep_45910 : FullData.keep ⟨45910, by decide⟩ = ⟨45914, by decide⟩ := by
  decide +kernel

/-- Original 45914: p = 559421, raw root = 285385, raw block offset 114. -/
theorem row00011_ordinaryPrime_45910 :
    K28OrdinaryPresentation.ordinaryPrime ⟨45910, by decide⟩ =
      Elkies28.K28Q071.datum097.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28C229.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨114, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28T00N028.rawData := by
    rw [Elkies28.K28T00N028.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28T01N003.rawData := by
    rw [Elkies28.K28T01N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q071.datum097 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨45910, by decide⟩) =
    Elkies28.K28Q071.datum097.primeIdeal
  rw [row00011_keep_45910]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨45914, by decide⟩ (by decide)

/-- Retained 59556 maps to original 59585; CSR exponent 1. -/
theorem row00011_keep_59556 : FullData.keep ⟨59556, by decide⟩ = ⟨59585, by decide⟩ := by
  decide +kernel

/-- Original 59585: p = 743731, raw root = 208939, raw block offset 185. -/
theorem row00011_ordinaryPrime_59556 :
    K28OrdinaryPresentation.ordinaryPrime ⟨59556, by decide⟩ =
      Elkies28.K28Z012.datum168.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum168 ∈ Elkies28.K28C297.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨185, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum168 ∈ Elkies28.K28T00N037.rawData := by
    rw [Elkies28.K28T00N037.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum168 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum168 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z012.datum168 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨59556, by decide⟩) =
    Elkies28.K28Z012.datum168.primeIdeal
  rw [row00011_keep_59556]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨59585, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 12, in increasing retained order. -/
def row00012_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨0, by decide⟩
    originalColumn := ⟨0, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨3, by decide⟩
    originalColumn := ⟨3, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨5, by decide⟩
    originalColumn := ⟨5, by decide⟩
    exponent := (4 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨24, by decide⟩
    originalColumn := ⟨24, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨37, by decide⟩
    originalColumn := ⟨37, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨301, by decide⟩
    originalColumn := ⟨301, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨700, by decide⟩
    originalColumn := ⟨700, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1005, by decide⟩
    originalColumn := ⟨1005, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1974, by decide⟩
    originalColumn := ⟨1974, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨2191, by decide⟩
    originalColumn := ⟨2191, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨11693, by decide⟩
    originalColumn := ⟨11693, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨14711, by decide⟩
    originalColumn := ⟨14711, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨29300, by decide⟩
    originalColumn := ⟨29300, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨37054, by decide⟩
    originalColumn := ⟨37054, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨78569, by decide⟩
    originalColumn := ⟨78716, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 0 maps to original 0; CSR exponent 1. -/
theorem row00012_keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem row00012_ordinaryPrime_00000 :
    K28OrdinaryPresentation.ordinaryPrime ⟨0, by decide⟩ =
      Elkies28.K28Special.column000.prime := by
  have hc : Elkies28.K28Special.column000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨0, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨0, by decide⟩) =
    Elkies28.K28Special.column000.prime
  rw [row00012_keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00012_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00012_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00012_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 3 maps to original 3; CSR exponent 1. -/
theorem row00012_keep_00003 : FullData.keep ⟨3, by decide⟩ = ⟨3, by decide⟩ := by
  decide +kernel

/-- Original 3: p = 3, raw root = special, raw block offset 3. -/
theorem row00012_ordinaryPrime_00003 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3, by decide⟩ =
      Elkies28.K28Special.column003.prime := by
  have hc : Elkies28.K28Special.column003 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨3, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column003 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column003 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column003 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column003 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3, by decide⟩) =
    Elkies28.K28Special.column003.prime
  rw [row00012_keep_00003]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3, by decide⟩ (by decide)

/-- Retained 5 maps to original 5; CSR exponent 4. -/
theorem row00012_keep_00005 : FullData.keep ⟨5, by decide⟩ = ⟨5, by decide⟩ := by
  decide +kernel

/-- Original 5: p = 5, raw root = special, raw block offset 5. -/
theorem row00012_ordinaryPrime_00005 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5, by decide⟩ =
      Elkies28.K28Special.column005.prime := by
  have hc : Elkies28.K28Special.column005 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨5, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column005 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column005 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column005 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column005 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5, by decide⟩) =
    Elkies28.K28Special.column005.prime
  rw [row00012_keep_00005]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00012_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00012_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00012_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00012_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00012_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00012_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00012_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00012_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00012_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00012_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00012_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00012_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00012_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00012_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00012_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00012_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00012_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00012_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 24 maps to original 24; CSR exponent 1. -/
theorem row00012_keep_00024 : FullData.keep ⟨24, by decide⟩ = ⟨24, by decide⟩ := by
  decide +kernel

/-- Original 24: p = 59, raw root = 58, raw block offset 24. -/
theorem row00012_ordinaryPrime_00024 :
    K28OrdinaryPresentation.ordinaryPrime ⟨24, by decide⟩ =
      Elkies28.K28R000.datum009.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨24, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨24, by decide⟩) =
    Elkies28.K28R000.datum009.primeIdeal
  rw [row00012_keep_00024]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨24, by decide⟩ (by decide)

/-- Retained 37 maps to original 37; CSR exponent 1. -/
theorem row00012_keep_00037 : FullData.keep ⟨37, by decide⟩ = ⟨37, by decide⟩ := by
  decide +kernel

/-- Original 37: p = 131, raw root = 95, raw block offset 37. -/
theorem row00012_ordinaryPrime_00037 :
    K28OrdinaryPresentation.ordinaryPrime ⟨37, by decide⟩ =
      Elkies28.K28R000.datum022.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨37, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum022 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨37, by decide⟩) =
    Elkies28.K28R000.datum022.primeIdeal
  rw [row00012_keep_00037]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨37, by decide⟩ (by decide)

/-- Retained 301 maps to original 301; CSR exponent 1. -/
theorem row00012_keep_00301 : FullData.keep ⟨301, by decide⟩ = ⟨301, by decide⟩ := by
  decide +kernel

/-- Original 301: p = 1901, raw root = 951, raw block offset 101. -/
theorem row00012_ordinaryPrime_00301 :
    K28OrdinaryPresentation.ordinaryPrime ⟨301, by decide⟩ =
      Elkies28.K28R001.datum086.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨101, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum086 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨301, by decide⟩) =
    Elkies28.K28R001.datum086.primeIdeal
  rw [row00012_keep_00301]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨301, by decide⟩ (by decide)

/-- Retained 700 maps to original 700; CSR exponent 1. -/
theorem row00012_keep_00700 : FullData.keep ⟨700, by decide⟩ = ⟨700, by decide⟩ := by
  decide +kernel

/-- Original 700: p = 5413, raw root = 2791, raw block offset 100. -/
theorem row00012_ordinaryPrime_00700 :
    K28OrdinaryPresentation.ordinaryPrime ⟨700, by decide⟩ =
      Elkies28.K28R003.datum085.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum085 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨100, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum085 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum085 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum085 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum085 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨700, by decide⟩) =
    Elkies28.K28R003.datum085.primeIdeal
  rw [row00012_keep_00700]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨700, by decide⟩ (by decide)

/-- Retained 1005 maps to original 1005; CSR exponent 1. -/
theorem row00012_keep_01005 : FullData.keep ⟨1005, by decide⟩ = ⟨1005, by decide⟩ := by
  decide +kernel

/-- Original 1005: p = 7867, raw root = 4335, raw block offset 5. -/
theorem row00012_ordinaryPrime_01005 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1005, by decide⟩ =
      Elkies28.K28R004.datum190.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum190 ∈ Elkies28.K28C005.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨5, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum190 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum190 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R004.datum190 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R004.datum190 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1005, by decide⟩) =
    Elkies28.K28R004.datum190.primeIdeal
  rw [row00012_keep_01005]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1005, by decide⟩ (by decide)

/-- Retained 1974 maps to original 1974; CSR exponent 1. -/
theorem row00012_keep_01974 : FullData.keep ⟨1974, by decide⟩ = ⟨1974, by decide⟩ := by
  decide +kernel

/-- Original 1974: p = 17123, raw root = 16308, raw block offset 174. -/
theorem row00012_ordinaryPrime_01974 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1974, by decide⟩ =
      Elkies28.K28R009.datum159.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum159 ∈ Elkies28.K28C009.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨174, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum159 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum159 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum159 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum159 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1974, by decide⟩) =
    Elkies28.K28R009.datum159.primeIdeal
  rw [row00012_keep_01974]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1974, by decide⟩ (by decide)

/-- Retained 2191 maps to original 2191; CSR exponent 1. -/
theorem row00012_keep_02191 : FullData.keep ⟨2191, by decide⟩ = ⟨2191, by decide⟩ := by
  decide +kernel

/-- Original 2191: p = 19309, raw root = 5654, raw block offset 191. -/
theorem row00012_ordinaryPrime_02191 :
    K28OrdinaryPresentation.ordinaryPrime ⟨2191, by decide⟩ =
      Elkies28.K28R010.datum176.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum176 ∈ Elkies28.K28C010.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨191, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum176 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum176 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R010.datum176 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R010.datum176 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨2191, by decide⟩) =
    Elkies28.K28R010.datum176.primeIdeal
  rw [row00012_keep_02191]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2191, by decide⟩ (by decide)

/-- Retained 11693 maps to original 11693; CSR exponent 1. -/
theorem row00012_keep_11693 : FullData.keep ⟨11693, by decide⟩ = ⟨11693, by decide⟩ := by
  decide +kernel

/-- Original 11693: p = 124213, raw root = 90195, raw block offset 93. -/
theorem row00012_ordinaryPrime_11693 :
    K28OrdinaryPresentation.ordinaryPrime ⟨11693, by decide⟩ =
      Elkies28.K28R058.datum076.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum076 ∈ Elkies28.K28C058.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨93, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum076 ∈ Elkies28.K28T00N007.rawData := by
    rw [Elkies28.K28T00N007.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum076 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R058.datum076 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R058.datum076 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨11693, by decide⟩) =
    Elkies28.K28R058.datum076.primeIdeal
  rw [row00012_keep_11693]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨11693, by decide⟩ (by decide)

/-- Retained 14711 maps to original 14711; CSR exponent 1. -/
theorem row00012_keep_14711 : FullData.keep ⟨14711, by decide⟩ = ⟨14711, by decide⟩ := by
  decide +kernel

/-- Original 14711: p = 159779, raw root = 107942, raw block offset 111. -/
theorem row00012_ordinaryPrime_14711 :
    K28OrdinaryPresentation.ordinaryPrime ⟨14711, by decide⟩ =
      Elkies28.K28R073.datum094.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum094 ∈ Elkies28.K28C073.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨111, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum094 ∈ Elkies28.K28T00N009.rawData := by
    rw [Elkies28.K28T00N009.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum094 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R073.datum094 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R073.datum094 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨14711, by decide⟩) =
    Elkies28.K28R073.datum094.primeIdeal
  rw [row00012_keep_14711]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨14711, by decide⟩ (by decide)

/-- Retained 29300 maps to original 29300; CSR exponent 1. -/
theorem row00012_keep_29300 : FullData.keep ⟨29300, by decide⟩ = ⟨29300, by decide⟩ := by
  decide +kernel

/-- Original 29300: p = 341771, raw root = 60317, raw block offset 100. -/
theorem row00012_ordinaryPrime_29300 :
    K28OrdinaryPresentation.ordinaryPrime ⟨29300, by decide⟩ =
      Elkies28.K28Q029.datum283.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum283 ∈ Elkies28.K28C146.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨100, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum283 ∈ Elkies28.K28T00N018.rawData := by
    rw [Elkies28.K28T00N018.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum283 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum283 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum283 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨29300, by decide⟩) =
    Elkies28.K28Q029.datum283.primeIdeal
  rw [row00012_keep_29300]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨29300, by decide⟩ (by decide)

/-- Retained 37054 maps to original 37054; CSR exponent 1. -/
theorem row00012_keep_37054 : FullData.keep ⟨37054, by decide⟩ = ⟨37054, by decide⟩ := by
  decide +kernel

/-- Original 37054: p = 442439, raw root = 81685, raw block offset 54. -/
theorem row00012_ordinaryPrime_37054 :
    K28OrdinaryPresentation.ordinaryPrime ⟨37054, by decide⟩ =
      Elkies28.K28Q049.datum037.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28C185.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨54, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28T00N023.rawData := by
    rw [Elkies28.K28T00N023.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q049.datum037 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨37054, by decide⟩) =
    Elkies28.K28Q049.datum037.primeIdeal
  rw [row00012_keep_37054]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨37054, by decide⟩ (by decide)

/-- Retained 78569 maps to original 78716; CSR exponent 1. -/
theorem row00012_keep_78569 : FullData.keep ⟨78569, by decide⟩ = ⟨78716, by decide⟩ := by
  decide +kernel

/-- Original 78716: p = 1003411, raw root = 695593, raw block offset 116. -/
theorem row00012_ordinaryPrime_78569 :
    K28OrdinaryPresentation.ordinaryPrime ⟨78569, by decide⟩ =
      Elkies28.K28Z031.datum299.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum299 ∈ Elkies28.K28C393.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨116, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum299 ∈ Elkies28.K28T00N049.rawData := by
    rw [Elkies28.K28T00N049.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum299 ∈ Elkies28.K28T01N006.rawData := by
    rw [Elkies28.K28T01N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum299 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z031.datum299 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h1)))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨78569, by decide⟩) =
    Elkies28.K28Z031.datum299.primeIdeal
  rw [row00012_keep_78569]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨78716, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 13, in increasing retained order. -/
def row00013_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-8 : ℤ) },
  { retainedColumn := ⟨4, by decide⟩
    originalColumn := ⟨4, by decide⟩
    exponent := (2 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨7, by decide⟩
    originalColumn := ⟨7, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨1128, by decide⟩
    originalColumn := ⟨1128, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1208, by decide⟩
    originalColumn := ⟨1208, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨10645, by decide⟩
    originalColumn := ⟨10645, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨11333, by decide⟩
    originalColumn := ⟨11333, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨20082, by decide⟩
    originalColumn := ⟨20082, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨28801, by decide⟩
    originalColumn := ⟨28801, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨29481, by decide⟩
    originalColumn := ⟨29481, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨54665, by decide⟩
    originalColumn := ⟨54676, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨68200, by decide⟩
    originalColumn := ⟨68273, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨89904, by decide⟩
    originalColumn := ⟨90184, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -8. -/
theorem row00013_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00013_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00013_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 4 maps to original 4; CSR exponent 2. -/
theorem row00013_keep_00004 : FullData.keep ⟨4, by decide⟩ = ⟨4, by decide⟩ := by
  decide +kernel

/-- Original 4: p = 3, raw root = special, raw block offset 4. -/
theorem row00013_ordinaryPrime_00004 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4, by decide⟩ =
      Elkies28.K28Special.column004.prime := by
  have hc : Elkies28.K28Special.column004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨4, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4, by decide⟩) =
    Elkies28.K28Special.column004.prime
  rw [row00013_keep_00004]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00013_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00013_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00013_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 7 maps to original 7; CSR exponent 1. -/
theorem row00013_keep_00007 : FullData.keep ⟨7, by decide⟩ = ⟨7, by decide⟩ := by
  decide +kernel

/-- Original 7: p = 5, raw root = special, raw block offset 7. -/
theorem row00013_ordinaryPrime_00007 :
    K28OrdinaryPresentation.ordinaryPrime ⟨7, by decide⟩ =
      Elkies28.K28Special.column007.prime := by
  have hc : Elkies28.K28Special.column007 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨7, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column007 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column007 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column007 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column007 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨7, by decide⟩) =
    Elkies28.K28Special.column007.prime
  rw [row00013_keep_00007]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨7, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00013_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00013_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00013_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00013_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00013_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00013_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00013_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00013_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00013_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00013_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00013_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00013_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00013_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00013_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00013_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 1128 maps to original 1128; CSR exponent 1. -/
theorem row00013_keep_01128 : FullData.keep ⟨1128, by decide⟩ = ⟨1128, by decide⟩ := by
  decide +kernel

/-- Original 1128: p = 9187, raw root = 1504, raw block offset 128. -/
theorem row00013_ordinaryPrime_01128 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1128, by decide⟩ =
      Elkies28.K28R005.datum113.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum113 ∈ Elkies28.K28C005.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨128, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum113 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum113 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum113 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R005.datum113 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1128, by decide⟩) =
    Elkies28.K28R005.datum113.primeIdeal
  rw [row00013_keep_01128]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1128, by decide⟩ (by decide)

/-- Retained 1208 maps to original 1208; CSR exponent 1. -/
theorem row00013_keep_01208 : FullData.keep ⟨1208, by decide⟩ = ⟨1208, by decide⟩ := by
  decide +kernel

/-- Original 1208: p = 9871, raw root = 5744, raw block offset 8. -/
theorem row00013_ordinaryPrime_01208 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1208, by decide⟩ =
      Elkies28.K28R005.datum193.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum193 ∈ Elkies28.K28C006.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum193 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum193 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum193 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R005.datum193 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1208, by decide⟩) =
    Elkies28.K28R005.datum193.primeIdeal
  rw [row00013_keep_01208]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1208, by decide⟩ (by decide)

/-- Retained 10645 maps to original 10645; CSR exponent 1. -/
theorem row00013_keep_10645 : FullData.keep ⟨10645, by decide⟩ = ⟨10645, by decide⟩ := by
  decide +kernel

/-- Original 10645: p = 112663, raw root = 112143, raw block offset 45. -/
theorem row00013_ordinaryPrime_10645 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10645, by decide⟩ =
      Elkies28.K28R053.datum028.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28C053.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨45, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28T00N006.rawData := by
    rw [Elkies28.K28T00N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R053.datum028 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10645, by decide⟩) =
    Elkies28.K28R053.datum028.primeIdeal
  rw [row00013_keep_10645]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10645, by decide⟩ (by decide)

/-- Retained 11333 maps to original 11333; CSR exponent 1. -/
theorem row00013_keep_11333 : FullData.keep ⟨11333, by decide⟩ = ⟨11333, by decide⟩ := by
  decide +kernel

/-- Original 11333: p = 119983, raw root = 66207, raw block offset 133. -/
theorem row00013_ordinaryPrime_11333 :
    K28OrdinaryPresentation.ordinaryPrime ⟨11333, by decide⟩ =
      Elkies28.K28R056.datum116.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28C056.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨133, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28T00N007.rawData := by
    rw [Elkies28.K28T00N007.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R056.datum116 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨11333, by decide⟩) =
    Elkies28.K28R056.datum116.primeIdeal
  rw [row00013_keep_11333]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨11333, by decide⟩ (by decide)

/-- Retained 20082 maps to original 20082; CSR exponent 1. -/
theorem row00013_keep_20082 : FullData.keep ⟨20082, by decide⟩ = ⟨20082, by decide⟩ := by
  decide +kernel

/-- Original 20082: p = 225503, raw root = 146960, raw block offset 82. -/
theorem row00013_ordinaryPrime_20082 :
    K28OrdinaryPresentation.ordinaryPrime ⟨20082, by decide⟩ =
      Elkies28.K28Q006.datum265.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum265 ∈ Elkies28.K28C100.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨82, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum265 ∈ Elkies28.K28T00N012.rawData := by
    rw [Elkies28.K28T00N012.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum265 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum265 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q006.datum265 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨20082, by decide⟩) =
    Elkies28.K28Q006.datum265.primeIdeal
  rw [row00013_keep_20082]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨20082, by decide⟩ (by decide)

/-- Retained 28801 maps to original 28801; CSR exponent 1. -/
theorem row00013_keep_28801 : FullData.keep ⟨28801, by decide⟩ = ⟨28801, by decide⟩ := by
  decide +kernel

/-- Original 28801: p = 335417, raw root = 301824, raw block offset 1. -/
theorem row00013_ordinaryPrime_28801 :
    K28OrdinaryPresentation.ordinaryPrime ⟨28801, by decide⟩ =
      Elkies28.K28Q028.datum184.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum184 ∈ Elkies28.K28C144.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum184 ∈ Elkies28.K28T00N018.rawData := by
    rw [Elkies28.K28T00N018.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum184 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum184 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum184 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨28801, by decide⟩) =
    Elkies28.K28Q028.datum184.primeIdeal
  rw [row00013_keep_28801]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨28801, by decide⟩ (by decide)

/-- Retained 29481 maps to original 29481; CSR exponent 1. -/
theorem row00013_keep_29481 : FullData.keep ⟨29481, by decide⟩ = ⟨29481, by decide⟩ := by
  decide +kernel

/-- Original 29481: p = 343997, raw root = 51825, raw block offset 81. -/
theorem row00013_ordinaryPrime_29481 :
    K28OrdinaryPresentation.ordinaryPrime ⟨29481, by decide⟩ =
      Elkies28.K28Q030.datum064.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28C147.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨81, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28T00N018.rawData := by
    rw [Elkies28.K28T00N018.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q030.datum064 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨29481, by decide⟩) =
    Elkies28.K28Q030.datum064.primeIdeal
  rw [row00013_keep_29481]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨29481, by decide⟩ (by decide)

/-- Retained 54665 maps to original 54676; CSR exponent 1. -/
theorem row00013_keep_54665 : FullData.keep ⟨54665, by decide⟩ = ⟨54676, by decide⟩ := by
  decide +kernel

/-- Original 54676: p = 677213, raw root = 267307, raw block offset 76. -/
theorem row00013_ordinaryPrime_54665 :
    K28OrdinaryPresentation.ordinaryPrime ⟨54665, by decide⟩ =
      Elkies28.K28Z007.datum259.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum259 ∈ Elkies28.K28C273.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨76, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum259 ∈ Elkies28.K28T00N034.rawData := by
    rw [Elkies28.K28T00N034.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum259 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum259 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum259 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨54665, by decide⟩) =
    Elkies28.K28Z007.datum259.primeIdeal
  rw [row00013_keep_54665]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨54676, by decide⟩ (by decide)

/-- Retained 68200 maps to original 68273; CSR exponent 1. -/
theorem row00013_keep_68200 : FullData.keep ⟨68200, by decide⟩ = ⟨68273, by decide⟩ := by
  decide +kernel

/-- Original 68273: p = 861293, raw root = 249027, raw block offset 73. -/
theorem row00013_ordinaryPrime_68200 :
    K28OrdinaryPresentation.ordinaryPrime ⟨68200, by decide⟩ =
      Elkies28.K28Z020.datum856.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28C341.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨73, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28T00N042.rawData := by
    rw [Elkies28.K28T00N042.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28T01N005.rawData := by
    rw [Elkies28.K28T01N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z020.datum856 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h1))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨68200, by decide⟩) =
    Elkies28.K28Z020.datum856.primeIdeal
  rw [row00013_keep_68200]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨68273, by decide⟩ (by decide)

/-- Retained 89904 maps to original 90184; CSR exponent 1. -/
theorem row00013_keep_89904 : FullData.keep ⟨89904, by decide⟩ = ⟨90184, by decide⟩ := by
  decide +kernel

/-- Original 90184: p = 1163137, raw root = 158744, raw block offset 184. -/
theorem row00013_ordinaryPrime_89904 :
    K28OrdinaryPresentation.ordinaryPrime ⟨89904, by decide⟩ =
      Elkies28.K28Z042.datum767.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum767 ∈ Elkies28.K28C450.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨184, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum767 ∈ Elkies28.K28T00N056.rawData := by
    rw [Elkies28.K28T00N056.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum767 ∈ Elkies28.K28T01N007.rawData := by
    rw [Elkies28.K28T01N007.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum767 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z042.datum767 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h1))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨89904, by decide⟩) =
    Elkies28.K28Z042.datum767.primeIdeal
  rw [row00013_keep_89904]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨90184, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 14, in increasing retained order. -/
def row00014_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨0, by decide⟩
    originalColumn := ⟨0, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨3, by decide⟩
    originalColumn := ⟨3, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨7, by decide⟩
    originalColumn := ⟨7, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨11, by decide⟩
    originalColumn := ⟨11, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨157, by decide⟩
    originalColumn := ⟨157, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨383, by decide⟩
    originalColumn := ⟨383, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1451, by decide⟩
    originalColumn := ⟨1451, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨3693, by decide⟩
    originalColumn := ⟨3693, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨5767, by decide⟩
    originalColumn := ⟨5767, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨5837, by decide⟩
    originalColumn := ⟨5837, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨7037, by decide⟩
    originalColumn := ⟨7037, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨13825, by decide⟩
    originalColumn := ⟨13825, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨16049, by decide⟩
    originalColumn := ⟨16049, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨56102, by decide⟩
    originalColumn := ⟨56118, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨86678, by decide⟩
    originalColumn := ⟨86907, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 0 maps to original 0; CSR exponent 1. -/
theorem row00014_keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem row00014_ordinaryPrime_00000 :
    K28OrdinaryPresentation.ordinaryPrime ⟨0, by decide⟩ =
      Elkies28.K28Special.column000.prime := by
  have hc : Elkies28.K28Special.column000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨0, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨0, by decide⟩) =
    Elkies28.K28Special.column000.prime
  rw [row00014_keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00014_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00014_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00014_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 3 maps to original 3; CSR exponent 1. -/
theorem row00014_keep_00003 : FullData.keep ⟨3, by decide⟩ = ⟨3, by decide⟩ := by
  decide +kernel

/-- Original 3: p = 3, raw root = special, raw block offset 3. -/
theorem row00014_ordinaryPrime_00003 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3, by decide⟩ =
      Elkies28.K28Special.column003.prime := by
  have hc : Elkies28.K28Special.column003 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨3, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column003 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column003 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column003 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column003 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3, by decide⟩) =
    Elkies28.K28Special.column003.prime
  rw [row00014_keep_00003]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00014_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00014_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00014_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 7 maps to original 7; CSR exponent 1. -/
theorem row00014_keep_00007 : FullData.keep ⟨7, by decide⟩ = ⟨7, by decide⟩ := by
  decide +kernel

/-- Original 7: p = 5, raw root = special, raw block offset 7. -/
theorem row00014_ordinaryPrime_00007 :
    K28OrdinaryPresentation.ordinaryPrime ⟨7, by decide⟩ =
      Elkies28.K28Special.column007.prime := by
  have hc : Elkies28.K28Special.column007 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨7, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column007 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column007 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column007 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column007 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨7, by decide⟩) =
    Elkies28.K28Special.column007.prime
  rw [row00014_keep_00007]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨7, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00014_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00014_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00014_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00014_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00014_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00014_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00014_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00014_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00014_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 11 maps to original 11; CSR exponent 1. -/
theorem row00014_keep_00011 : FullData.keep ⟨11, by decide⟩ = ⟨11, by decide⟩ := by
  decide +kernel

/-- Original 11: p = 17, raw root = special, raw block offset 11. -/
theorem row00014_ordinaryPrime_00011 :
    K28OrdinaryPresentation.ordinaryPrime ⟨11, by decide⟩ =
      Elkies28.K28Special.column011.prime := by
  have hc : Elkies28.K28Special.column011 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨11, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column011 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column011 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column011 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column011 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨11, by decide⟩) =
    Elkies28.K28Special.column011.prime
  rw [row00014_keep_00011]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨11, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00014_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00014_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00014_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00014_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00014_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00014_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 157 maps to original 157; CSR exponent 1. -/
theorem row00014_keep_00157 : FullData.keep ⟨157, by decide⟩ = ⟨157, by decide⟩ := by
  decide +kernel

/-- Original 157: p = 821, raw root = 128, raw block offset 157. -/
theorem row00014_ordinaryPrime_00157 :
    K28OrdinaryPresentation.ordinaryPrime ⟨157, by decide⟩ =
      Elkies28.K28R000.datum142.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨157, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum142 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨157, by decide⟩) =
    Elkies28.K28R000.datum142.primeIdeal
  rw [row00014_keep_00157]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨157, by decide⟩ (by decide)

/-- Retained 383 maps to original 383; CSR exponent 1. -/
theorem row00014_keep_00383 : FullData.keep ⟨383, by decide⟩ = ⟨383, by decide⟩ := by
  decide +kernel

/-- Original 383: p = 2657, raw root = 847, raw block offset 183. -/
theorem row00014_ordinaryPrime_00383 :
    K28OrdinaryPresentation.ordinaryPrime ⟨383, by decide⟩ =
      Elkies28.K28R001.datum168.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum168 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨183, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum168 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum168 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum168 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum168 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨383, by decide⟩) =
    Elkies28.K28R001.datum168.primeIdeal
  rw [row00014_keep_00383]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨383, by decide⟩ (by decide)

/-- Retained 1451 maps to original 1451; CSR exponent 1. -/
theorem row00014_keep_01451 : FullData.keep ⟨1451, by decide⟩ = ⟨1451, by decide⟩ := by
  decide +kernel

/-- Original 1451: p = 12269, raw root = 680, raw block offset 51. -/
theorem row00014_ordinaryPrime_01451 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1451, by decide⟩ =
      Elkies28.K28R007.datum036.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum036 ∈ Elkies28.K28C007.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨51, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum036 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (hc))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum036 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum036 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R007.datum036 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1451, by decide⟩) =
    Elkies28.K28R007.datum036.primeIdeal
  rw [row00014_keep_01451]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1451, by decide⟩ (by decide)

/-- Retained 3693 maps to original 3693; CSR exponent 1. -/
theorem row00014_keep_03693 : FullData.keep ⟨3693, by decide⟩ = ⟨3693, by decide⟩ := by
  decide +kernel

/-- Original 3693: p = 35083, raw root = 10949, raw block offset 93. -/
theorem row00014_ordinaryPrime_03693 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3693, by decide⟩ =
      Elkies28.K28R018.datum078.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum078 ∈ Elkies28.K28C018.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨93, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum078 ∈ Elkies28.K28T00N002.rawData := by
    rw [Elkies28.K28T00N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum078 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R018.datum078 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R018.datum078 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3693, by decide⟩) =
    Elkies28.K28R018.datum078.primeIdeal
  rw [row00014_keep_03693]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3693, by decide⟩ (by decide)

/-- Retained 5767 maps to original 5767; CSR exponent 1. -/
theorem row00014_keep_05767 : FullData.keep ⟨5767, by decide⟩ = ⟨5767, by decide⟩ := by
  decide +kernel

/-- Original 5767: p = 57587, raw root = 17439, raw block offset 167. -/
theorem row00014_ordinaryPrime_05767 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5767, by decide⟩ =
      Elkies28.K28R028.datum150.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum150 ∈ Elkies28.K28C028.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨167, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum150 ∈ Elkies28.K28T00N003.rawData := by
    rw [Elkies28.K28T00N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum150 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum150 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum150 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5767, by decide⟩) =
    Elkies28.K28R028.datum150.primeIdeal
  rw [row00014_keep_05767]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5767, by decide⟩ (by decide)

/-- Retained 5837 maps to original 5837; CSR exponent 1. -/
theorem row00014_keep_05837 : FullData.keep ⟨5837, by decide⟩ = ⟨5837, by decide⟩ := by
  decide +kernel

/-- Original 5837: p = 58369, raw root = 17568, raw block offset 37. -/
theorem row00014_ordinaryPrime_05837 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5837, by decide⟩ =
      Elkies28.K28R029.datum020.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28C029.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨37, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28T00N003.rawData := by
    rw [Elkies28.K28T00N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R029.datum020 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5837, by decide⟩) =
    Elkies28.K28R029.datum020.primeIdeal
  rw [row00014_keep_05837]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5837, by decide⟩ (by decide)

/-- Retained 7037 maps to original 7037; CSR exponent 1. -/
theorem row00014_keep_07037 : FullData.keep ⟨7037, by decide⟩ = ⟨7037, by decide⟩ := by
  decide +kernel

/-- Original 7037: p = 71347, raw root = 62150, raw block offset 37. -/
theorem row00014_ordinaryPrime_07037 :
    K28OrdinaryPresentation.ordinaryPrime ⟨7037, by decide⟩ =
      Elkies28.K28R035.datum020.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum020 ∈ Elkies28.K28C035.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨37, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum020 ∈ Elkies28.K28T00N004.rawData := by
    rw [Elkies28.K28T00N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum020 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R035.datum020 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R035.datum020 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨7037, by decide⟩) =
    Elkies28.K28R035.datum020.primeIdeal
  rw [row00014_keep_07037]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨7037, by decide⟩ (by decide)

/-- Retained 13825 maps to original 13825; CSR exponent 1. -/
theorem row00014_keep_13825 : FullData.keep ⟨13825, by decide⟩ = ⟨13825, by decide⟩ := by
  decide +kernel

/-- Original 13825: p = 149143, raw root = 108054, raw block offset 25. -/
theorem row00014_ordinaryPrime_13825 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13825, by decide⟩ =
      Elkies28.K28R069.datum008.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum008 ∈ Elkies28.K28C069.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨25, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum008 ∈ Elkies28.K28T00N008.rawData := by
    rw [Elkies28.K28T00N008.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum008 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R069.datum008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13825, by decide⟩) =
    Elkies28.K28R069.datum008.primeIdeal
  rw [row00014_keep_13825]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13825, by decide⟩ (by decide)

/-- Retained 16049 maps to original 16049; CSR exponent 1. -/
theorem row00014_keep_16049 : FullData.keep ⟨16049, by decide⟩ = ⟨16049, by decide⟩ := by
  decide +kernel

/-- Original 16049: p = 175277, raw root = 137864, raw block offset 49. -/
theorem row00014_ordinaryPrime_16049 :
    K28OrdinaryPresentation.ordinaryPrime ⟨16049, by decide⟩ =
      Elkies28.K28R080.datum032.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28C080.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨49, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28T00N010.rawData := by
    rw [Elkies28.K28T00N010.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum032 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨16049, by decide⟩) =
    Elkies28.K28R080.datum032.primeIdeal
  rw [row00014_keep_16049]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨16049, by decide⟩ (by decide)

/-- Retained 56102 maps to original 56118; CSR exponent 1. -/
theorem row00014_keep_56102 : FullData.keep ⟨56102, by decide⟩ = ⟨56118, by decide⟩ := by
  decide +kernel

/-- Original 56118: p = 696623, raw root = 464454, raw block offset 118. -/
theorem row00014_ordinaryPrime_56102 :
    K28OrdinaryPresentation.ordinaryPrime ⟨56102, by decide⟩ =
      Elkies28.K28Z008.datum701.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum701 ∈ Elkies28.K28C280.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨118, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum701 ∈ Elkies28.K28T00N035.rawData := by
    rw [Elkies28.K28T00N035.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum701 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum701 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum701 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨56102, by decide⟩) =
    Elkies28.K28Z008.datum701.primeIdeal
  rw [row00014_keep_56102]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨56118, by decide⟩ (by decide)

/-- Retained 86678 maps to original 86907; CSR exponent 1. -/
theorem row00014_keep_86678 : FullData.keep ⟨86678, by decide⟩ = ⟨86907, by decide⟩ := by
  decide +kernel

/-- Original 86907: p = 1116911, raw root = 1045724, raw block offset 107. -/
theorem row00014_ordinaryPrime_86678 :
    K28OrdinaryPresentation.ordinaryPrime ⟨86678, by decide⟩ =
      Elkies28.K28Z039.datum490.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28C434.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨107, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28T00N054.rawData := by
    rw [Elkies28.K28T00N054.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28T01N006.rawData := by
    rw [Elkies28.K28T01N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z039.datum490 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h1)))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨86678, by decide⟩) =
    Elkies28.K28Z039.datum490.primeIdeal
  rw [row00014_keep_86678]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨86907, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 15, in increasing retained order. -/
def row00015_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨0, by decide⟩
    originalColumn := ⟨0, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨4, by decide⟩
    originalColumn := ⟨4, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨5, by decide⟩
    originalColumn := ⟨5, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨11, by decide⟩
    originalColumn := ⟨11, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨14, by decide⟩
    originalColumn := ⟨14, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨22, by decide⟩
    originalColumn := ⟨22, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨42, by decide⟩
    originalColumn := ⟨42, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨57, by decide⟩
    originalColumn := ⟨57, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨68, by decide⟩
    originalColumn := ⟨68, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨94, by decide⟩
    originalColumn := ⟨94, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨124, by decide⟩
    originalColumn := ⟨124, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨152, by decide⟩
    originalColumn := ⟨152, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨193, by decide⟩
    originalColumn := ⟨193, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨241, by decide⟩
    originalColumn := ⟨241, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6476, by decide⟩
    originalColumn := ⟨6476, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6931, by decide⟩
    originalColumn := ⟨6931, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨29104, by decide⟩
    originalColumn := ⟨29104, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨50941, by decide⟩
    originalColumn := ⟨50950, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨85058, by decide⟩
    originalColumn := ⟨85269, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 0 maps to original 0; CSR exponent 1. -/
theorem row00015_keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem row00015_ordinaryPrime_00000 :
    K28OrdinaryPresentation.ordinaryPrime ⟨0, by decide⟩ =
      Elkies28.K28Special.column000.prime := by
  have hc : Elkies28.K28Special.column000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨0, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨0, by decide⟩) =
    Elkies28.K28Special.column000.prime
  rw [row00015_keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00015_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00015_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00015_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 4 maps to original 4; CSR exponent 1. -/
theorem row00015_keep_00004 : FullData.keep ⟨4, by decide⟩ = ⟨4, by decide⟩ := by
  decide +kernel

/-- Original 4: p = 3, raw root = special, raw block offset 4. -/
theorem row00015_ordinaryPrime_00004 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4, by decide⟩ =
      Elkies28.K28Special.column004.prime := by
  have hc : Elkies28.K28Special.column004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨4, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4, by decide⟩) =
    Elkies28.K28Special.column004.prime
  rw [row00015_keep_00004]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4, by decide⟩ (by decide)

/-- Retained 5 maps to original 5; CSR exponent 1. -/
theorem row00015_keep_00005 : FullData.keep ⟨5, by decide⟩ = ⟨5, by decide⟩ := by
  decide +kernel

/-- Original 5: p = 5, raw root = special, raw block offset 5. -/
theorem row00015_ordinaryPrime_00005 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5, by decide⟩ =
      Elkies28.K28Special.column005.prime := by
  have hc : Elkies28.K28Special.column005 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨5, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column005 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column005 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column005 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column005 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5, by decide⟩) =
    Elkies28.K28Special.column005.prime
  rw [row00015_keep_00005]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00015_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00015_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00015_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00015_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00015_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00015_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00015_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00015_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00015_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00015_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00015_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00015_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 11 maps to original 11; CSR exponent 1. -/
theorem row00015_keep_00011 : FullData.keep ⟨11, by decide⟩ = ⟨11, by decide⟩ := by
  decide +kernel

/-- Original 11: p = 17, raw root = special, raw block offset 11. -/
theorem row00015_ordinaryPrime_00011 :
    K28OrdinaryPresentation.ordinaryPrime ⟨11, by decide⟩ =
      Elkies28.K28Special.column011.prime := by
  have hc : Elkies28.K28Special.column011 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨11, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column011 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column011 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column011 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column011 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨11, by decide⟩) =
    Elkies28.K28Special.column011.prime
  rw [row00015_keep_00011]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨11, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00015_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00015_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00015_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00015_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00015_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00015_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 14 maps to original 14; CSR exponent 1. -/
theorem row00015_keep_00014 : FullData.keep ⟨14, by decide⟩ = ⟨14, by decide⟩ := by
  decide +kernel

/-- Original 14: p = 19, raw root = special, raw block offset 14. -/
theorem row00015_ordinaryPrime_00014 :
    K28OrdinaryPresentation.ordinaryPrime ⟨14, by decide⟩ =
      Elkies28.K28Special.column014.prime := by
  have hc : Elkies28.K28Special.column014 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨14, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column014 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column014 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column014 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column014 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨14, by decide⟩) =
    Elkies28.K28Special.column014.prime
  rw [row00015_keep_00014]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨14, by decide⟩ (by decide)

/-- Retained 22 maps to original 22; CSR exponent 1. -/
theorem row00015_keep_00022 : FullData.keep ⟨22, by decide⟩ = ⟨22, by decide⟩ := by
  decide +kernel

/-- Original 22: p = 59, raw root = 22, raw block offset 22. -/
theorem row00015_ordinaryPrime_00022 :
    K28OrdinaryPresentation.ordinaryPrime ⟨22, by decide⟩ =
      Elkies28.K28R000.datum007.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨22, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum007 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨22, by decide⟩) =
    Elkies28.K28R000.datum007.primeIdeal
  rw [row00015_keep_00022]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨22, by decide⟩ (by decide)

/-- Retained 42 maps to original 42; CSR exponent 1. -/
theorem row00015_keep_00042 : FullData.keep ⟨42, by decide⟩ = ⟨42, by decide⟩ := by
  decide +kernel

/-- Original 42: p = 157, raw root = 93, raw block offset 42. -/
theorem row00015_ordinaryPrime_00042 :
    K28OrdinaryPresentation.ordinaryPrime ⟨42, by decide⟩ =
      Elkies28.K28R000.datum027.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨42, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum027 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨42, by decide⟩) =
    Elkies28.K28R000.datum027.primeIdeal
  rw [row00015_keep_00042]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨42, by decide⟩ (by decide)

/-- Retained 57 maps to original 57; CSR exponent 1. -/
theorem row00015_keep_00057 : FullData.keep ⟨57, by decide⟩ = ⟨57, by decide⟩ := by
  decide +kernel

/-- Original 57: p = 257, raw root = 205, raw block offset 57. -/
theorem row00015_ordinaryPrime_00057 :
    K28OrdinaryPresentation.ordinaryPrime ⟨57, by decide⟩ =
      Elkies28.K28R000.datum042.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum042 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨57, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum042 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum042 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum042 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum042 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨57, by decide⟩) =
    Elkies28.K28R000.datum042.primeIdeal
  rw [row00015_keep_00057]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨57, by decide⟩ (by decide)

/-- Retained 68 maps to original 68; CSR exponent 1. -/
theorem row00015_keep_00068 : FullData.keep ⟨68, by decide⟩ = ⟨68, by decide⟩ := by
  decide +kernel

/-- Original 68: p = 311, raw root = 243, raw block offset 68. -/
theorem row00015_ordinaryPrime_00068 :
    K28OrdinaryPresentation.ordinaryPrime ⟨68, by decide⟩ =
      Elkies28.K28R000.datum053.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨68, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum053 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨68, by decide⟩) =
    Elkies28.K28R000.datum053.primeIdeal
  rw [row00015_keep_00068]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨68, by decide⟩ (by decide)

/-- Retained 94 maps to original 94; CSR exponent 1. -/
theorem row00015_keep_00094 : FullData.keep ⟨94, by decide⟩ = ⟨94, by decide⟩ := by
  decide +kernel

/-- Original 94: p = 457, raw root = 48, raw block offset 94. -/
theorem row00015_ordinaryPrime_00094 :
    K28OrdinaryPresentation.ordinaryPrime ⟨94, by decide⟩ =
      Elkies28.K28R000.datum079.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum079 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨94, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum079 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum079 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum079 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum079 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨94, by decide⟩) =
    Elkies28.K28R000.datum079.primeIdeal
  rw [row00015_keep_00094]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨94, by decide⟩ (by decide)

/-- Retained 124 maps to original 124; CSR exponent 1. -/
theorem row00015_keep_00124 : FullData.keep ⟨124, by decide⟩ = ⟨124, by decide⟩ := by
  decide +kernel

/-- Original 124: p = 641, raw root = 206, raw block offset 124. -/
theorem row00015_ordinaryPrime_00124 :
    K28OrdinaryPresentation.ordinaryPrime ⟨124, by decide⟩ =
      Elkies28.K28R000.datum109.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨124, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum109 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨124, by decide⟩) =
    Elkies28.K28R000.datum109.primeIdeal
  rw [row00015_keep_00124]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨124, by decide⟩ (by decide)

/-- Retained 152 maps to original 152; CSR exponent 1. -/
theorem row00015_keep_00152 : FullData.keep ⟨152, by decide⟩ = ⟨152, by decide⟩ := by
  decide +kernel

/-- Original 152: p = 787, raw root = 757, raw block offset 152. -/
theorem row00015_ordinaryPrime_00152 :
    K28OrdinaryPresentation.ordinaryPrime ⟨152, by decide⟩ =
      Elkies28.K28R000.datum137.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum137 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨152, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum137 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum137 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum137 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum137 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨152, by decide⟩) =
    Elkies28.K28R000.datum137.primeIdeal
  rw [row00015_keep_00152]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨152, by decide⟩ (by decide)

/-- Retained 193 maps to original 193; CSR exponent 1. -/
theorem row00015_keep_00193 : FullData.keep ⟨193, by decide⟩ = ⟨193, by decide⟩ := by
  decide +kernel

/-- Original 193: p = 1019, raw root = 162, raw block offset 193. -/
theorem row00015_ordinaryPrime_00193 :
    K28OrdinaryPresentation.ordinaryPrime ⟨193, by decide⟩ =
      Elkies28.K28R000.datum178.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨193, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum178 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨193, by decide⟩) =
    Elkies28.K28R000.datum178.primeIdeal
  rw [row00015_keep_00193]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨193, by decide⟩ (by decide)

/-- Retained 241 maps to original 241; CSR exponent 1. -/
theorem row00015_keep_00241 : FullData.keep ⟨241, by decide⟩ = ⟨241, by decide⟩ := by
  decide +kernel

/-- Original 241: p = 1303, raw root = 1162, raw block offset 41. -/
theorem row00015_ordinaryPrime_00241 :
    K28OrdinaryPresentation.ordinaryPrime ⟨241, by decide⟩ =
      Elkies28.K28R001.datum026.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum026 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨41, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum026 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum026 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum026 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum026 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨241, by decide⟩) =
    Elkies28.K28R001.datum026.primeIdeal
  rw [row00015_keep_00241]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨241, by decide⟩ (by decide)

/-- Retained 6476 maps to original 6476; CSR exponent 1. -/
theorem row00015_keep_06476 : FullData.keep ⟨6476, by decide⟩ = ⟨6476, by decide⟩ := by
  decide +kernel

/-- Original 6476: p = 65179, raw root = 45921, raw block offset 76. -/
theorem row00015_ordinaryPrime_06476 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6476, by decide⟩ =
      Elkies28.K28R032.datum059.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum059 ∈ Elkies28.K28C032.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨76, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum059 ∈ Elkies28.K28T00N004.rawData := by
    rw [Elkies28.K28T00N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum059 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum059 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum059 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6476, by decide⟩) =
    Elkies28.K28R032.datum059.primeIdeal
  rw [row00015_keep_06476]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6476, by decide⟩ (by decide)

/-- Retained 6931 maps to original 6931; CSR exponent 1. -/
theorem row00015_keep_06931 : FullData.keep ⟨6931, by decide⟩ = ⟨6931, by decide⟩ := by
  decide +kernel

/-- Original 6931: p = 70199, raw root = 18764, raw block offset 131. -/
theorem row00015_ordinaryPrime_06931 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6931, by decide⟩ =
      Elkies28.K28R034.datum114.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum114 ∈ Elkies28.K28C034.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨131, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum114 ∈ Elkies28.K28T00N004.rawData := by
    rw [Elkies28.K28T00N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum114 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R034.datum114 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R034.datum114 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6931, by decide⟩) =
    Elkies28.K28R034.datum114.primeIdeal
  rw [row00015_keep_06931]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6931, by decide⟩ (by decide)

/-- Retained 29104 maps to original 29104; CSR exponent 1. -/
theorem row00015_keep_29104 : FullData.keep ⟨29104, by decide⟩ = ⟨29104, by decide⟩ := by
  decide +kernel

/-- Original 29104: p = 339103, raw root = 239158, raw block offset 104. -/
theorem row00015_ordinaryPrime_29104 :
    K28OrdinaryPresentation.ordinaryPrime ⟨29104, by decide⟩ =
      Elkies28.K28Q029.datum087.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28C145.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨104, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28T00N018.rawData := by
    rw [Elkies28.K28T00N018.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨29104, by decide⟩) =
    Elkies28.K28Q029.datum087.primeIdeal
  rw [row00015_keep_29104]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨29104, by decide⟩ (by decide)

/-- Retained 50941 maps to original 50950; CSR exponent 1. -/
theorem row00015_keep_50941 : FullData.keep ⟨50941, by decide⟩ = ⟨50950, by decide⟩ := by
  decide +kernel

/-- Original 50950: p = 626581, raw root = 257959, raw block offset 150. -/
theorem row00015_ordinaryPrime_50941 :
    K28OrdinaryPresentation.ordinaryPrime ⟨50941, by decide⟩ =
      Elkies28.K28Z003.datum533.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum533 ∈ Elkies28.K28C254.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨150, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum533 ∈ Elkies28.K28T00N031.rawData := by
    rw [Elkies28.K28T00N031.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum533 ∈ Elkies28.K28T01N003.rawData := by
    rw [Elkies28.K28T01N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum533 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum533 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨50941, by decide⟩) =
    Elkies28.K28Z003.datum533.primeIdeal
  rw [row00015_keep_50941]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨50950, by decide⟩ (by decide)

/-- Retained 85058 maps to original 85269; CSR exponent 1. -/
theorem row00015_keep_85058 : FullData.keep ⟨85058, by decide⟩ = ⟨85269, by decide⟩ := by
  decide +kernel

/-- Original 85269: p = 1094089, raw root = 1015967, raw block offset 69. -/
theorem row00015_ordinaryPrime_85058 :
    K28OrdinaryPresentation.ordinaryPrime ⟨85058, by decide⟩ =
      Elkies28.K28Z037.datum852.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28C426.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨69, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28T00N053.rawData := by
    rw [Elkies28.K28T00N053.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28T01N006.rawData := by
    rw [Elkies28.K28T01N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h1)))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨85058, by decide⟩) =
    Elkies28.K28Z037.datum852.primeIdeal
  rw [row00015_keep_85058]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨85269, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 16, in increasing retained order. -/
def row00016_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨4, by decide⟩
    originalColumn := ⟨4, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨19, by decide⟩
    originalColumn := ⟨19, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨24, by decide⟩
    originalColumn := ⟨24, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨60, by decide⟩
    originalColumn := ⟨60, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨131, by decide⟩
    originalColumn := ⟨131, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨170, by decide⟩
    originalColumn := ⟨170, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨326, by decide⟩
    originalColumn := ⟨326, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨337, by decide⟩
    originalColumn := ⟨337, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨523, by decide⟩
    originalColumn := ⟨523, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨704, by decide⟩
    originalColumn := ⟨704, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨743, by decide⟩
    originalColumn := ⟨743, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1614, by decide⟩
    originalColumn := ⟨1614, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨4455, by decide⟩
    originalColumn := ⟨4455, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨10860, by decide⟩
    originalColumn := ⟨10860, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨16025, by decide⟩
    originalColumn := ⟨16025, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨25010, by decide⟩
    originalColumn := ⟨25010, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00016_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00016_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00016_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 4 maps to original 4; CSR exponent 1. -/
theorem row00016_keep_00004 : FullData.keep ⟨4, by decide⟩ = ⟨4, by decide⟩ := by
  decide +kernel

/-- Original 4: p = 3, raw root = special, raw block offset 4. -/
theorem row00016_ordinaryPrime_00004 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4, by decide⟩ =
      Elkies28.K28Special.column004.prime := by
  have hc : Elkies28.K28Special.column004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨4, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4, by decide⟩) =
    Elkies28.K28Special.column004.prime
  rw [row00016_keep_00004]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00016_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00016_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00016_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00016_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00016_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00016_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00016_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00016_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00016_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00016_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00016_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00016_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00016_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00016_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00016_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00016_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00016_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00016_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 19 maps to original 19; CSR exponent 1. -/
theorem row00016_keep_00019 : FullData.keep ⟨19, by decide⟩ = ⟨19, by decide⟩ := by
  decide +kernel

/-- Original 19: p = 41, raw root = 21, raw block offset 19. -/
theorem row00016_ordinaryPrime_00019 :
    K28OrdinaryPresentation.ordinaryPrime ⟨19, by decide⟩ =
      Elkies28.K28R000.datum004.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨19, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨19, by decide⟩) =
    Elkies28.K28R000.datum004.primeIdeal
  rw [row00016_keep_00019]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨19, by decide⟩ (by decide)

/-- Retained 24 maps to original 24; CSR exponent 1. -/
theorem row00016_keep_00024 : FullData.keep ⟨24, by decide⟩ = ⟨24, by decide⟩ := by
  decide +kernel

/-- Original 24: p = 59, raw root = 58, raw block offset 24. -/
theorem row00016_ordinaryPrime_00024 :
    K28OrdinaryPresentation.ordinaryPrime ⟨24, by decide⟩ =
      Elkies28.K28R000.datum009.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨24, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨24, by decide⟩) =
    Elkies28.K28R000.datum009.primeIdeal
  rw [row00016_keep_00024]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨24, by decide⟩ (by decide)

/-- Retained 60 maps to original 60; CSR exponent 1. -/
theorem row00016_keep_00060 : FullData.keep ⟨60, by decide⟩ = ⟨60, by decide⟩ := by
  decide +kernel

/-- Original 60: p = 269, raw root = 115, raw block offset 60. -/
theorem row00016_ordinaryPrime_00060 :
    K28OrdinaryPresentation.ordinaryPrime ⟨60, by decide⟩ =
      Elkies28.K28R000.datum045.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨60, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum045 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨60, by decide⟩) =
    Elkies28.K28R000.datum045.primeIdeal
  rw [row00016_keep_00060]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨60, by decide⟩ (by decide)

/-- Retained 131 maps to original 131; CSR exponent 1. -/
theorem row00016_keep_00131 : FullData.keep ⟨131, by decide⟩ = ⟨131, by decide⟩ := by
  decide +kernel

/-- Original 131: p = 659, raw root = 229, raw block offset 131. -/
theorem row00016_ordinaryPrime_00131 :
    K28OrdinaryPresentation.ordinaryPrime ⟨131, by decide⟩ =
      Elkies28.K28R000.datum116.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨131, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum116 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨131, by decide⟩) =
    Elkies28.K28R000.datum116.primeIdeal
  rw [row00016_keep_00131]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨131, by decide⟩ (by decide)

/-- Retained 170 maps to original 170; CSR exponent 1. -/
theorem row00016_keep_00170 : FullData.keep ⟨170, by decide⟩ = ⟨170, by decide⟩ := by
  decide +kernel

/-- Original 170: p = 907, raw root = 434, raw block offset 170. -/
theorem row00016_ordinaryPrime_00170 :
    K28OrdinaryPresentation.ordinaryPrime ⟨170, by decide⟩ =
      Elkies28.K28R000.datum155.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨170, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum155 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨170, by decide⟩) =
    Elkies28.K28R000.datum155.primeIdeal
  rw [row00016_keep_00170]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨170, by decide⟩ (by decide)

/-- Retained 326 maps to original 326; CSR exponent 1. -/
theorem row00016_keep_00326 : FullData.keep ⟨326, by decide⟩ = ⟨326, by decide⟩ := by
  decide +kernel

/-- Original 326: p = 2113, raw root = 1997, raw block offset 126. -/
theorem row00016_ordinaryPrime_00326 :
    K28OrdinaryPresentation.ordinaryPrime ⟨326, by decide⟩ =
      Elkies28.K28R001.datum111.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨126, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum111 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨326, by decide⟩) =
    Elkies28.K28R001.datum111.primeIdeal
  rw [row00016_keep_00326]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨326, by decide⟩ (by decide)

/-- Retained 337 maps to original 337; CSR exponent 1. -/
theorem row00016_keep_00337 : FullData.keep ⟨337, by decide⟩ = ⟨337, by decide⟩ := by
  decide +kernel

/-- Original 337: p = 2267, raw root = 2170, raw block offset 137. -/
theorem row00016_ordinaryPrime_00337 :
    K28OrdinaryPresentation.ordinaryPrime ⟨337, by decide⟩ =
      Elkies28.K28R001.datum122.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨137, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum122 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨337, by decide⟩) =
    Elkies28.K28R001.datum122.primeIdeal
  rw [row00016_keep_00337]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨337, by decide⟩ (by decide)

/-- Retained 523 maps to original 523; CSR exponent 1. -/
theorem row00016_keep_00523 : FullData.keep ⟨523, by decide⟩ = ⟨523, by decide⟩ := by
  decide +kernel

/-- Original 523: p = 3823, raw root = 3358, raw block offset 123. -/
theorem row00016_ordinaryPrime_00523 :
    K28OrdinaryPresentation.ordinaryPrime ⟨523, by decide⟩ =
      Elkies28.K28R002.datum108.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨123, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum108 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨523, by decide⟩) =
    Elkies28.K28R002.datum108.primeIdeal
  rw [row00016_keep_00523]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨523, by decide⟩ (by decide)

/-- Retained 704 maps to original 704; CSR exponent 1. -/
theorem row00016_keep_00704 : FullData.keep ⟨704, by decide⟩ = ⟨704, by decide⟩ := by
  decide +kernel

/-- Original 704: p = 5437, raw root = 661, raw block offset 104. -/
theorem row00016_ordinaryPrime_00704 :
    K28OrdinaryPresentation.ordinaryPrime ⟨704, by decide⟩ =
      Elkies28.K28R003.datum089.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨104, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum089 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨704, by decide⟩) =
    Elkies28.K28R003.datum089.primeIdeal
  rw [row00016_keep_00704]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨704, by decide⟩ (by decide)

/-- Retained 743 maps to original 743; CSR exponent 1. -/
theorem row00016_keep_00743 : FullData.keep ⟨743, by decide⟩ = ⟨743, by decide⟩ := by
  decide +kernel

/-- Original 743: p = 5827, raw root = 2741, raw block offset 143. -/
theorem row00016_ordinaryPrime_00743 :
    K28OrdinaryPresentation.ordinaryPrime ⟨743, by decide⟩ =
      Elkies28.K28R003.datum128.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨143, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum128 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨743, by decide⟩) =
    Elkies28.K28R003.datum128.primeIdeal
  rw [row00016_keep_00743]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨743, by decide⟩ (by decide)

/-- Retained 1614 maps to original 1614; CSR exponent 1. -/
theorem row00016_keep_01614 : FullData.keep ⟨1614, by decide⟩ = ⟨1614, by decide⟩ := by
  decide +kernel

/-- Original 1614: p = 13697, raw root = 12725, raw block offset 14. -/
theorem row00016_ordinaryPrime_01614 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1614, by decide⟩ =
      Elkies28.K28R007.datum199.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28C008.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨14, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R007.datum199 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1614, by decide⟩) =
    Elkies28.K28R007.datum199.primeIdeal
  rw [row00016_keep_01614]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1614, by decide⟩ (by decide)

/-- Retained 4455 maps to original 4455; CSR exponent 1. -/
theorem row00016_keep_04455 : FullData.keep ⟨4455, by decide⟩ = ⟨4455, by decide⟩ := by
  decide +kernel

/-- Original 4455: p = 43543, raw root = 6547, raw block offset 55. -/
theorem row00016_ordinaryPrime_04455 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4455, by decide⟩ =
      Elkies28.K28R022.datum040.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28C022.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨55, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28T00N002.rawData := by
    rw [Elkies28.K28T00N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R022.datum040 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4455, by decide⟩) =
    Elkies28.K28R022.datum040.primeIdeal
  rw [row00016_keep_04455]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4455, by decide⟩ (by decide)

/-- Retained 10860 maps to original 10860; CSR exponent 1. -/
theorem row00016_keep_10860 : FullData.keep ⟨10860, by decide⟩ = ⟨10860, by decide⟩ := by
  decide +kernel

/-- Original 10860: p = 115151, raw root = 73178, raw block offset 60. -/
theorem row00016_ordinaryPrime_10860 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10860, by decide⟩ =
      Elkies28.K28R054.datum043.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28C054.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨60, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28T00N006.rawData := by
    rw [Elkies28.K28T00N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (hc)))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R054.datum043 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10860, by decide⟩) =
    Elkies28.K28R054.datum043.primeIdeal
  rw [row00016_keep_10860]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10860, by decide⟩ (by decide)

/-- Retained 16025 maps to original 16025; CSR exponent 1. -/
theorem row00016_keep_16025 : FullData.keep ⟨16025, by decide⟩ = ⟨16025, by decide⟩ := by
  decide +kernel

/-- Original 16025: p = 175013, raw root = 102453, raw block offset 25. -/
theorem row00016_ordinaryPrime_16025 :
    K28OrdinaryPresentation.ordinaryPrime ⟨16025, by decide⟩ =
      Elkies28.K28R080.datum008.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28C080.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨25, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28T00N010.rawData := by
    rw [Elkies28.K28T00N010.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R080.datum008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨16025, by decide⟩) =
    Elkies28.K28R080.datum008.primeIdeal
  rw [row00016_keep_16025]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨16025, by decide⟩ (by decide)

/-- Retained 25010 maps to original 25010; CSR exponent 1. -/
theorem row00016_keep_25010 : FullData.keep ⟨25010, by decide⟩ = ⟨25010, by decide⟩ := by
  decide +kernel

/-- Original 25010: p = 287059, raw root = 231979, raw block offset 10. -/
theorem row00016_ordinaryPrime_25010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨25010, by decide⟩ =
      Elkies28.K28Q018.datum393.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28C125.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28T00N015.rawData := by
    rw [Elkies28.K28T00N015.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q018.datum393 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨25010, by decide⟩) =
    Elkies28.K28Q018.datum393.primeIdeal
  rw [row00016_keep_25010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨25010, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 17, in increasing retained order. -/
def row00017_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-8 : ℤ) },
  { retainedColumn := ⟨3, by decide⟩
    originalColumn := ⟨3, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨7, by decide⟩
    originalColumn := ⟨7, by decide⟩
    exponent := (2 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨25, by decide⟩
    originalColumn := ⟨25, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨126, by decide⟩
    originalColumn := ⟨126, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨370, by decide⟩
    originalColumn := ⟨370, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨799, by decide⟩
    originalColumn := ⟨799, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1125, by decide⟩
    originalColumn := ⟨1125, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1664, by decide⟩
    originalColumn := ⟨1664, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨5327, by decide⟩
    originalColumn := ⟨5327, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨5712, by decide⟩
    originalColumn := ⟨5712, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨9030, by decide⟩
    originalColumn := ⟨9030, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨50153, by decide⟩
    originalColumn := ⟨50161, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨59305, by decide⟩
    originalColumn := ⟨59332, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨88552, by decide⟩
    originalColumn := ⟨88806, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -8. -/
theorem row00017_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00017_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00017_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 3 maps to original 3; CSR exponent 1. -/
theorem row00017_keep_00003 : FullData.keep ⟨3, by decide⟩ = ⟨3, by decide⟩ := by
  decide +kernel

/-- Original 3: p = 3, raw root = special, raw block offset 3. -/
theorem row00017_ordinaryPrime_00003 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3, by decide⟩ =
      Elkies28.K28Special.column003.prime := by
  have hc : Elkies28.K28Special.column003 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨3, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column003 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column003 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column003 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column003 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3, by decide⟩) =
    Elkies28.K28Special.column003.prime
  rw [row00017_keep_00003]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00017_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00017_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00017_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 7 maps to original 7; CSR exponent 2. -/
theorem row00017_keep_00007 : FullData.keep ⟨7, by decide⟩ = ⟨7, by decide⟩ := by
  decide +kernel

/-- Original 7: p = 5, raw root = special, raw block offset 7. -/
theorem row00017_ordinaryPrime_00007 :
    K28OrdinaryPresentation.ordinaryPrime ⟨7, by decide⟩ =
      Elkies28.K28Special.column007.prime := by
  have hc : Elkies28.K28Special.column007 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨7, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column007 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column007 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column007 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column007 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨7, by decide⟩) =
    Elkies28.K28Special.column007.prime
  rw [row00017_keep_00007]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨7, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00017_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00017_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00017_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00017_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00017_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00017_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00017_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00017_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00017_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00017_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00017_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00017_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00017_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00017_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00017_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 25 maps to original 25; CSR exponent 1. -/
theorem row00017_keep_00025 : FullData.keep ⟨25, by decide⟩ = ⟨25, by decide⟩ := by
  decide +kernel

/-- Original 25: p = 67, raw root = 51, raw block offset 25. -/
theorem row00017_ordinaryPrime_00025 :
    K28OrdinaryPresentation.ordinaryPrime ⟨25, by decide⟩ =
      Elkies28.K28R000.datum010.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨25, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨25, by decide⟩) =
    Elkies28.K28R000.datum010.primeIdeal
  rw [row00017_keep_00025]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨25, by decide⟩ (by decide)

/-- Retained 126 maps to original 126; CSR exponent 1. -/
theorem row00017_keep_00126 : FullData.keep ⟨126, by decide⟩ = ⟨126, by decide⟩ := by
  decide +kernel

/-- Original 126: p = 641, raw root = 638, raw block offset 126. -/
theorem row00017_ordinaryPrime_00126 :
    K28OrdinaryPresentation.ordinaryPrime ⟨126, by decide⟩ =
      Elkies28.K28R000.datum111.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨126, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum111 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨126, by decide⟩) =
    Elkies28.K28R000.datum111.primeIdeal
  rw [row00017_keep_00126]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨126, by decide⟩ (by decide)

/-- Retained 370 maps to original 370; CSR exponent 1. -/
theorem row00017_keep_00370 : FullData.keep ⟨370, by decide⟩ = ⟨370, by decide⟩ := by
  decide +kernel

/-- Original 370: p = 2551, raw root = 483, raw block offset 170. -/
theorem row00017_ordinaryPrime_00370 :
    K28OrdinaryPresentation.ordinaryPrime ⟨370, by decide⟩ =
      Elkies28.K28R001.datum155.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨170, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum155 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨370, by decide⟩) =
    Elkies28.K28R001.datum155.primeIdeal
  rw [row00017_keep_00370]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨370, by decide⟩ (by decide)

/-- Retained 799 maps to original 799; CSR exponent 1. -/
theorem row00017_keep_00799 : FullData.keep ⟨799, by decide⟩ = ⟨799, by decide⟩ := by
  decide +kernel

/-- Original 799: p = 6211, raw root = 4342, raw block offset 199. -/
theorem row00017_ordinaryPrime_00799 :
    K28OrdinaryPresentation.ordinaryPrime ⟨799, by decide⟩ =
      Elkies28.K28R003.datum184.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28C003.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨199, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R003.datum184 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨799, by decide⟩) =
    Elkies28.K28R003.datum184.primeIdeal
  rw [row00017_keep_00799]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨799, by decide⟩ (by decide)

/-- Retained 1125 maps to original 1125; CSR exponent 1. -/
theorem row00017_keep_01125 : FullData.keep ⟨1125, by decide⟩ = ⟨1125, by decide⟩ := by
  decide +kernel

/-- Original 1125: p = 9151, raw root = 6453, raw block offset 125. -/
theorem row00017_ordinaryPrime_01125 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1125, by decide⟩ =
      Elkies28.K28R005.datum110.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum110 ∈ Elkies28.K28C005.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨125, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum110 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum110 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R005.datum110 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R005.datum110 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1125, by decide⟩) =
    Elkies28.K28R005.datum110.primeIdeal
  rw [row00017_keep_01125]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1125, by decide⟩ (by decide)

/-- Retained 1664 maps to original 1664; CSR exponent 1. -/
theorem row00017_keep_01664 : FullData.keep ⟨1664, by decide⟩ = ⟨1664, by decide⟩ := by
  decide +kernel

/-- Original 1664: p = 14159, raw root = 1877, raw block offset 64. -/
theorem row00017_ordinaryPrime_01664 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1664, by decide⟩ =
      Elkies28.K28R008.datum049.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum049 ∈ Elkies28.K28C008.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨64, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum049 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum049 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum049 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum049 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1664, by decide⟩) =
    Elkies28.K28R008.datum049.primeIdeal
  rw [row00017_keep_01664]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1664, by decide⟩ (by decide)

/-- Retained 5327 maps to original 5327; CSR exponent 1. -/
theorem row00017_keep_05327 : FullData.keep ⟨5327, by decide⟩ = ⟨5327, by decide⟩ := by
  decide +kernel

/-- Original 5327: p = 52951, raw root = 37910, raw block offset 127. -/
theorem row00017_ordinaryPrime_05327 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5327, by decide⟩ =
      Elkies28.K28R026.datum110.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum110 ∈ Elkies28.K28C026.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨127, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum110 ∈ Elkies28.K28T00N003.rawData := by
    rw [Elkies28.K28T00N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum110 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R026.datum110 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R026.datum110 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5327, by decide⟩) =
    Elkies28.K28R026.datum110.primeIdeal
  rw [row00017_keep_05327]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5327, by decide⟩ (by decide)

/-- Retained 5712 maps to original 5712; CSR exponent 1. -/
theorem row00017_keep_05712 : FullData.keep ⟨5712, by decide⟩ = ⟨5712, by decide⟩ := by
  decide +kernel

/-- Original 5712: p = 56989, raw root = 34201, raw block offset 112. -/
theorem row00017_ordinaryPrime_05712 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5712, by decide⟩ =
      Elkies28.K28R028.datum095.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum095 ∈ Elkies28.K28C028.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨112, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum095 ∈ Elkies28.K28T00N003.rawData := by
    rw [Elkies28.K28T00N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum095 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum095 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum095 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5712, by decide⟩) =
    Elkies28.K28R028.datum095.primeIdeal
  rw [row00017_keep_05712]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5712, by decide⟩ (by decide)

/-- Retained 9030 maps to original 9030; CSR exponent 1. -/
theorem row00017_keep_09030 : FullData.keep ⟨9030, by decide⟩ = ⟨9030, by decide⟩ := by
  decide +kernel

/-- Original 9030: p = 93491, raw root = 10991, raw block offset 30. -/
theorem row00017_ordinaryPrime_09030 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9030, by decide⟩ =
      Elkies28.K28R045.datum013.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28C045.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨30, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28T00N005.rawData := by
    rw [Elkies28.K28T00N005.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9030, by decide⟩) =
    Elkies28.K28R045.datum013.primeIdeal
  rw [row00017_keep_09030]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9030, by decide⟩ (by decide)

/-- Retained 50153 maps to original 50161; CSR exponent 1. -/
theorem row00017_keep_50153 : FullData.keep ⟨50153, by decide⟩ = ⟨50161, by decide⟩ := by
  decide +kernel

/-- Original 50161: p = 615607, raw root = 460399, raw block offset 161. -/
theorem row00017_ordinaryPrime_50153 :
    K28OrdinaryPresentation.ordinaryPrime ⟨50153, by decide⟩ =
      Elkies28.K28Z002.datum744.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum744 ∈ Elkies28.K28C250.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨161, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum744 ∈ Elkies28.K28T00N031.rawData := by
    rw [Elkies28.K28T00N031.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum744 ∈ Elkies28.K28T01N003.rawData := by
    rw [Elkies28.K28T01N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum744 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z002.datum744 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨50153, by decide⟩) =
    Elkies28.K28Z002.datum744.primeIdeal
  rw [row00017_keep_50153]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨50161, by decide⟩ (by decide)

/-- Retained 59305 maps to original 59332; CSR exponent 1. -/
theorem row00017_keep_59305 : FullData.keep ⟨59305, by decide⟩ = ⟨59332, by decide⟩ := by
  decide +kernel

/-- Original 59332: p = 740171, raw root = 701847, raw block offset 132. -/
theorem row00017_ordinaryPrime_59305 :
    K28OrdinaryPresentation.ordinaryPrime ⟨59305, by decide⟩ =
      Elkies28.K28Z011.datum915.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28C296.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨132, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28T00N037.rawData := by
    rw [Elkies28.K28T00N037.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h0))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z011.datum915 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨59305, by decide⟩) =
    Elkies28.K28Z011.datum915.primeIdeal
  rw [row00017_keep_59305]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨59332, by decide⟩ (by decide)

/-- Retained 88552 maps to original 88806; CSR exponent 1. -/
theorem row00017_keep_88552 : FullData.keep ⟨88552, by decide⟩ = ⟨88806, by decide⟩ := by
  decide +kernel

/-- Original 88806: p = 1145059, raw root = 805276, raw block offset 6. -/
theorem row00017_ordinaryPrime_88552 :
    K28OrdinaryPresentation.ordinaryPrime ⟨88552, by decide⟩ =
      Elkies28.K28Z041.datum389.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28C444.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28T00N055.rawData := by
    rw [Elkies28.K28T00N055.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28T01N006.rawData := by
    rw [Elkies28.K28T01N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h1)))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨88552, by decide⟩) =
    Elkies28.K28Z041.datum389.primeIdeal
  rw [row00017_keep_88552]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨88806, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 18, in increasing retained order. -/
def row00018_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨3, by decide⟩
    originalColumn := ⟨3, by decide⟩
    exponent := (3 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-3 : ℤ) },
  { retainedColumn := ⟨7, by decide⟩
    originalColumn := ⟨7, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨17, by decide⟩
    originalColumn := ⟨17, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨169, by decide⟩
    originalColumn := ⟨169, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨235, by decide⟩
    originalColumn := ⟨235, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨240, by decide⟩
    originalColumn := ⟨240, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1760, by decide⟩
    originalColumn := ⟨1760, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1907, by decide⟩
    originalColumn := ⟨1907, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨5692, by decide⟩
    originalColumn := ⟨5692, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨13679, by decide⟩
    originalColumn := ⟨13679, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨24538, by decide⟩
    originalColumn := ⟨24538, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨51300, by decide⟩
    originalColumn := ⟨51309, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨56168, by decide⟩
    originalColumn := ⟨56185, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨83880, by decide⟩
    originalColumn := ⟨84076, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00018_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00018_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00018_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 3 maps to original 3; CSR exponent 3. -/
theorem row00018_keep_00003 : FullData.keep ⟨3, by decide⟩ = ⟨3, by decide⟩ := by
  decide +kernel

/-- Original 3: p = 3, raw root = special, raw block offset 3. -/
theorem row00018_ordinaryPrime_00003 :
    K28OrdinaryPresentation.ordinaryPrime ⟨3, by decide⟩ =
      Elkies28.K28Special.column003.prime := by
  have hc : Elkies28.K28Special.column003 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨3, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column003 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column003 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column003 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column003 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨3, by decide⟩) =
    Elkies28.K28Special.column003.prime
  rw [row00018_keep_00003]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -3. -/
theorem row00018_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00018_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00018_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 7 maps to original 7; CSR exponent 1. -/
theorem row00018_keep_00007 : FullData.keep ⟨7, by decide⟩ = ⟨7, by decide⟩ := by
  decide +kernel

/-- Original 7: p = 5, raw root = special, raw block offset 7. -/
theorem row00018_ordinaryPrime_00007 :
    K28OrdinaryPresentation.ordinaryPrime ⟨7, by decide⟩ =
      Elkies28.K28Special.column007.prime := by
  have hc : Elkies28.K28Special.column007 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨7, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column007 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column007 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column007 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column007 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨7, by decide⟩) =
    Elkies28.K28Special.column007.prime
  rw [row00018_keep_00007]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨7, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00018_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00018_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00018_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00018_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00018_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00018_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00018_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00018_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00018_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00018_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00018_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00018_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00018_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00018_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00018_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 17 maps to original 17; CSR exponent 1. -/
theorem row00018_keep_00017 : FullData.keep ⟨17, by decide⟩ = ⟨17, by decide⟩ := by
  decide +kernel

/-- Original 17: p = 41, raw root = 17, raw block offset 17. -/
theorem row00018_ordinaryPrime_00017 :
    K28OrdinaryPresentation.ordinaryPrime ⟨17, by decide⟩ =
      Elkies28.K28R000.datum002.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨17, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum002 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨17, by decide⟩) =
    Elkies28.K28R000.datum002.primeIdeal
  rw [row00018_keep_00017]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨17, by decide⟩ (by decide)

/-- Retained 169 maps to original 169; CSR exponent 1. -/
theorem row00018_keep_00169 : FullData.keep ⟨169, by decide⟩ = ⟨169, by decide⟩ := by
  decide +kernel

/-- Original 169: p = 907, raw root = 347, raw block offset 169. -/
theorem row00018_ordinaryPrime_00169 :
    K28OrdinaryPresentation.ordinaryPrime ⟨169, by decide⟩ =
      Elkies28.K28R000.datum154.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨169, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum154 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨169, by decide⟩) =
    Elkies28.K28R000.datum154.primeIdeal
  rw [row00018_keep_00169]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨169, by decide⟩ (by decide)

/-- Retained 235 maps to original 235; CSR exponent 1. -/
theorem row00018_keep_00235 : FullData.keep ⟨235, by decide⟩ = ⟨235, by decide⟩ := by
  decide +kernel

/-- Original 235: p = 1283, raw root = 723, raw block offset 35. -/
theorem row00018_ordinaryPrime_00235 :
    K28OrdinaryPresentation.ordinaryPrime ⟨235, by decide⟩ =
      Elkies28.K28R001.datum020.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨35, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum020 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨235, by decide⟩) =
    Elkies28.K28R001.datum020.primeIdeal
  rw [row00018_keep_00235]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨235, by decide⟩ (by decide)

/-- Retained 240 maps to original 240; CSR exponent 1. -/
theorem row00018_keep_00240 : FullData.keep ⟨240, by decide⟩ = ⟨240, by decide⟩ := by
  decide +kernel

/-- Original 240: p = 1301, raw root = 1073, raw block offset 40. -/
theorem row00018_ordinaryPrime_00240 :
    K28OrdinaryPresentation.ordinaryPrime ⟨240, by decide⟩ =
      Elkies28.K28R001.datum025.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum025 ∈ Elkies28.K28C001.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨40, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum025 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum025 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R001.datum025 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R001.datum025 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨240, by decide⟩) =
    Elkies28.K28R001.datum025.primeIdeal
  rw [row00018_keep_00240]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨240, by decide⟩ (by decide)

/-- Retained 1760 maps to original 1760; CSR exponent 1. -/
theorem row00018_keep_01760 : FullData.keep ⟨1760, by decide⟩ = ⟨1760, by decide⟩ := by
  decide +kernel

/-- Original 1760: p = 15061, raw root = 13895, raw block offset 160. -/
theorem row00018_ordinaryPrime_01760 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1760, by decide⟩ =
      Elkies28.K28R008.datum145.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum145 ∈ Elkies28.K28C008.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨160, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum145 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum145 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R008.datum145 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R008.datum145 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1760, by decide⟩) =
    Elkies28.K28R008.datum145.primeIdeal
  rw [row00018_keep_01760]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1760, by decide⟩ (by decide)

/-- Retained 1907 maps to original 1907; CSR exponent 1. -/
theorem row00018_keep_01907 : FullData.keep ⟨1907, by decide⟩ = ⟨1907, by decide⟩ := by
  decide +kernel

/-- Original 1907: p = 16529, raw root = 8256, raw block offset 107. -/
theorem row00018_ordinaryPrime_01907 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1907, by decide⟩ =
      Elkies28.K28R009.datum092.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum092 ∈ Elkies28.K28C009.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨107, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum092 ∈ Elkies28.K28T00N001.rawData := by
    rw [Elkies28.K28T00N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum092 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R009.datum092 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R009.datum092 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1907, by decide⟩) =
    Elkies28.K28R009.datum092.primeIdeal
  rw [row00018_keep_01907]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1907, by decide⟩ (by decide)

/-- Retained 5692 maps to original 5692; CSR exponent 1. -/
theorem row00018_keep_05692 : FullData.keep ⟨5692, by decide⟩ = ⟨5692, by decide⟩ := by
  decide +kernel

/-- Original 5692: p = 56783, raw root = 9834, raw block offset 92. -/
theorem row00018_ordinaryPrime_05692 :
    K28OrdinaryPresentation.ordinaryPrime ⟨5692, by decide⟩ =
      Elkies28.K28R028.datum075.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28C028.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨92, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28T00N003.rawData := by
    rw [Elkies28.K28T00N003.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R028.datum075 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨5692, by decide⟩) =
    Elkies28.K28R028.datum075.primeIdeal
  rw [row00018_keep_05692]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5692, by decide⟩ (by decide)

/-- Retained 13679 maps to original 13679; CSR exponent 1. -/
theorem row00018_keep_13679 : FullData.keep ⟨13679, by decide⟩ = ⟨13679, by decide⟩ := by
  decide +kernel

/-- Original 13679: p = 147613, raw root = 17631, raw block offset 79. -/
theorem row00018_ordinaryPrime_13679 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13679, by decide⟩ =
      Elkies28.K28R068.datum062.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum062 ∈ Elkies28.K28C068.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨79, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum062 ∈ Elkies28.K28T00N008.rawData := by
    rw [Elkies28.K28T00N008.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum062 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R068.datum062 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R068.datum062 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13679, by decide⟩) =
    Elkies28.K28R068.datum062.primeIdeal
  rw [row00018_keep_13679]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13679, by decide⟩ (by decide)

/-- Retained 24538 maps to original 24538; CSR exponent 1. -/
theorem row00018_keep_24538 : FullData.keep ⟨24538, by decide⟩ = ⟨24538, by decide⟩ := by
  decide +kernel

/-- Original 24538: p = 281381, raw root = 216569, raw block offset 138. -/
theorem row00018_ordinaryPrime_24538 :
    K28OrdinaryPresentation.ordinaryPrime ⟨24538, by decide⟩ =
      Elkies28.K28Q017.datum321.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum321 ∈ Elkies28.K28C122.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨138, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum321 ∈ Elkies28.K28T00N015.rawData := by
    rw [Elkies28.K28T00N015.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum321 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum321 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q017.datum321 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨24538, by decide⟩) =
    Elkies28.K28Q017.datum321.primeIdeal
  rw [row00018_keep_24538]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨24538, by decide⟩ (by decide)

/-- Retained 51300 maps to original 51309; CSR exponent 1. -/
theorem row00018_keep_51300 : FullData.keep ⟨51300, by decide⟩ = ⟨51309, by decide⟩ := by
  decide +kernel

/-- Original 51309: p = 631409, raw root = 159531, raw block offset 109. -/
theorem row00018_ordinaryPrime_51300 :
    K28OrdinaryPresentation.ordinaryPrime ⟨51300, by decide⟩ =
      Elkies28.K28Z003.datum892.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28C256.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨109, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28T00N032.rawData := by
    rw [Elkies28.K28T00N032.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z003.datum892 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨51300, by decide⟩) =
    Elkies28.K28Z003.datum892.primeIdeal
  rw [row00018_keep_51300]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨51309, by decide⟩ (by decide)

/-- Retained 56168 maps to original 56185; CSR exponent 1. -/
theorem row00018_keep_56168 : FullData.keep ⟨56168, by decide⟩ = ⟨56185, by decide⟩ := by
  decide +kernel

/-- Original 56185: p = 697457, raw root = 223286, raw block offset 185. -/
theorem row00018_ordinaryPrime_56168 :
    K28OrdinaryPresentation.ordinaryPrime ⟨56168, by decide⟩ =
      Elkies28.K28Z008.datum768.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum768 ∈ Elkies28.K28C280.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨185, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum768 ∈ Elkies28.K28T00N035.rawData := by
    rw [Elkies28.K28T00N035.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum768 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum768 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum768 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨56168, by decide⟩) =
    Elkies28.K28Z008.datum768.primeIdeal
  rw [row00018_keep_56168]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨56185, by decide⟩ (by decide)

/-- Retained 83880 maps to original 84076; CSR exponent 1. -/
theorem row00018_keep_83880 : FullData.keep ⟨83880, by decide⟩ = ⟨84076, by decide⟩ := by
  decide +kernel

/-- Original 84076: p = 1077793, raw root = 812761, raw block offset 76. -/
theorem row00018_ordinaryPrime_83880 :
    K28OrdinaryPresentation.ordinaryPrime ⟨83880, by decide⟩ =
      Elkies28.K28Z036.datum659.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28C420.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨76, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28T00N052.rawData := by
    rw [Elkies28.K28T00N052.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28T01N006.rawData := by
    rw [Elkies28.K28T01N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z036.datum659 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h1)))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨83880, by decide⟩) =
    Elkies28.K28Z036.datum659.primeIdeal
  rw [row00018_keep_83880]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨84076, by decide⟩ (by decide)

/-- Every nonzero signed entry of genuine row 19, in increasing retained order. -/
def row00019_column_choices : List SignedColumnChoice := [
  { retainedColumn := ⟨0, by decide⟩
    originalColumn := ⟨0, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨1, by decide⟩
    originalColumn := ⟨1, by decide⟩
    exponent := (-10 : ℤ) },
  { retainedColumn := ⟨4, by decide⟩
    originalColumn := ⟨4, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6, by decide⟩
    originalColumn := ⟨6, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨8, by decide⟩
    originalColumn := ⟨8, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨9, by decide⟩
    originalColumn := ⟨9, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨10, by decide⟩
    originalColumn := ⟨10, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨12, by decide⟩
    originalColumn := ⟨12, by decide⟩
    exponent := (-2 : ℤ) },
  { retainedColumn := ⟨13, by decide⟩
    originalColumn := ⟨13, by decide⟩
    exponent := (-1 : ℤ) },
  { retainedColumn := ⟨15, by decide⟩
    originalColumn := ⟨15, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨32, by decide⟩
    originalColumn := ⟨32, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨151, by decide⟩
    originalColumn := ⟨151, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨539, by decide⟩
    originalColumn := ⟨539, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨4697, by decide⟩
    originalColumn := ⟨4697, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨6423, by decide⟩
    originalColumn := ⟨6423, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨11115, by decide⟩
    originalColumn := ⟨11115, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨19461, by decide⟩
    originalColumn := ⟨19461, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨26673, by decide⟩
    originalColumn := ⟨26673, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨32948, by decide⟩
    originalColumn := ⟨32948, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨55104, by decide⟩
    originalColumn := ⟨55119, by decide⟩
    exponent := (1 : ℤ) },
  { retainedColumn := ⟨62465, by decide⟩
    originalColumn := ⟨62503, by decide⟩
    exponent := (1 : ℤ) },
  ]

/-- Retained 0 maps to original 0; CSR exponent 1. -/
theorem row00019_keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem row00019_ordinaryPrime_00000 :
    K28OrdinaryPresentation.ordinaryPrime ⟨0, by decide⟩ =
      Elkies28.K28Special.column000.prime := by
  have hc : Elkies28.K28Special.column000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨0, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨0, by decide⟩) =
    Elkies28.K28Special.column000.prime
  rw [row00019_keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; CSR exponent -10. -/
theorem row00019_keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem row00019_ordinaryPrime_00001 :
    K28OrdinaryPresentation.ordinaryPrime ⟨1, by decide⟩ =
      Elkies28.K28Special.column001.prime := by
  have hc : Elkies28.K28Special.column001 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨1, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column001 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column001 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column001 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column001 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨1, by decide⟩) =
    Elkies28.K28Special.column001.prime
  rw [row00019_keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 4 maps to original 4; CSR exponent 1. -/
theorem row00019_keep_00004 : FullData.keep ⟨4, by decide⟩ = ⟨4, by decide⟩ := by
  decide +kernel

/-- Original 4: p = 3, raw root = special, raw block offset 4. -/
theorem row00019_ordinaryPrime_00004 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4, by decide⟩ =
      Elkies28.K28Special.column004.prime := by
  have hc : Elkies28.K28Special.column004 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨4, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column004 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column004 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column004 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column004 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4, by decide⟩) =
    Elkies28.K28Special.column004.prime
  rw [row00019_keep_00004]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; CSR exponent -2. -/
theorem row00019_keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem row00019_ordinaryPrime_00006 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6, by decide⟩ =
      Elkies28.K28Special.column006.prime := by
  have hc : Elkies28.K28Special.column006 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨6, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column006 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6, by decide⟩) =
    Elkies28.K28Special.column006.prime
  rw [row00019_keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; CSR exponent -2. -/
theorem row00019_keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem row00019_ordinaryPrime_00008 :
    K28OrdinaryPresentation.ordinaryPrime ⟨8, by decide⟩ =
      Elkies28.K28Special.column008.prime := by
  have hc : Elkies28.K28Special.column008 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨8, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column008 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column008 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column008 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column008 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨8, by decide⟩) =
    Elkies28.K28Special.column008.prime
  rw [row00019_keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; CSR exponent -1. -/
theorem row00019_keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem row00019_ordinaryPrime_00009 :
    K28OrdinaryPresentation.ordinaryPrime ⟨9, by decide⟩ =
      Elkies28.K28Special.column009.prime := by
  have hc : Elkies28.K28Special.column009 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨9, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column009 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column009 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column009 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column009 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨9, by decide⟩) =
    Elkies28.K28Special.column009.prime
  rw [row00019_keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; CSR exponent -2. -/
theorem row00019_keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem row00019_ordinaryPrime_00010 :
    K28OrdinaryPresentation.ordinaryPrime ⟨10, by decide⟩ =
      Elkies28.K28Special.column010.prime := by
  have hc : Elkies28.K28Special.column010 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨10, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column010 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column010 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column010 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column010 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨10, by decide⟩) =
    Elkies28.K28Special.column010.prime
  rw [row00019_keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; CSR exponent -2. -/
theorem row00019_keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem row00019_ordinaryPrime_00012 :
    K28OrdinaryPresentation.ordinaryPrime ⟨12, by decide⟩ =
      Elkies28.K28Special.column012.prime := by
  have hc : Elkies28.K28Special.column012 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨12, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column012 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column012 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column012 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column012 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨12, by decide⟩) =
    Elkies28.K28Special.column012.prime
  rw [row00019_keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; CSR exponent -1. -/
theorem row00019_keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem row00019_ordinaryPrime_00013 :
    K28OrdinaryPresentation.ordinaryPrime ⟨13, by decide⟩ =
      Elkies28.K28Special.column013.prime := by
  have hc : Elkies28.K28Special.column013 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨13, by decide, rfl⟩
  have h0 : Elkies28.K28Special.column013 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Special.column013 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Special.column013 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Special.column013 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨13, by decide⟩) =
    Elkies28.K28Special.column013.prime
  rw [row00019_keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 15 maps to original 15; CSR exponent 1. -/
theorem row00019_keep_00015 : FullData.keep ⟨15, by decide⟩ = ⟨15, by decide⟩ := by
  decide +kernel

/-- Original 15: p = 29, raw root = 11, raw block offset 15. -/
theorem row00019_ordinaryPrime_00015 :
    K28OrdinaryPresentation.ordinaryPrime ⟨15, by decide⟩ =
      Elkies28.K28R000.datum000.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum000 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨15, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum000 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum000 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum000 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum000 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨15, by decide⟩) =
    Elkies28.K28R000.datum000.primeIdeal
  rw [row00019_keep_00015]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨15, by decide⟩ (by decide)

/-- Retained 32 maps to original 32; CSR exponent 1. -/
theorem row00019_keep_00032 : FullData.keep ⟨32, by decide⟩ = ⟨32, by decide⟩ := by
  decide +kernel

/-- Original 32: p = 107, raw root = 33, raw block offset 32. -/
theorem row00019_ordinaryPrime_00032 :
    K28OrdinaryPresentation.ordinaryPrime ⟨32, by decide⟩ =
      Elkies28.K28R000.datum017.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨32, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum017 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨32, by decide⟩) =
    Elkies28.K28R000.datum017.primeIdeal
  rw [row00019_keep_00032]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨32, by decide⟩ (by decide)

/-- Retained 151 maps to original 151; CSR exponent 1. -/
theorem row00019_keep_00151 : FullData.keep ⟨151, by decide⟩ = ⟨151, by decide⟩ := by
  decide +kernel

/-- Original 151: p = 773, raw root = 324, raw block offset 151. -/
theorem row00019_ordinaryPrime_00151 :
    K28OrdinaryPresentation.ordinaryPrime ⟨151, by decide⟩ =
      Elkies28.K28R000.datum136.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28C000.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨151, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R000.datum136 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨151, by decide⟩) =
    Elkies28.K28R000.datum136.primeIdeal
  rw [row00019_keep_00151]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨151, by decide⟩ (by decide)

/-- Retained 539 maps to original 539; CSR exponent 1. -/
theorem row00019_keep_00539 : FullData.keep ⟨539, by decide⟩ = ⟨539, by decide⟩ := by
  decide +kernel

/-- Original 539: p = 3989, raw root = 3032, raw block offset 139. -/
theorem row00019_ordinaryPrime_00539 :
    K28OrdinaryPresentation.ordinaryPrime ⟨539, by decide⟩ =
      Elkies28.K28R002.datum124.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28C002.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨139, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28T00N000.rawData := by
    rw [Elkies28.K28T00N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R002.datum124 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨539, by decide⟩) =
    Elkies28.K28R002.datum124.primeIdeal
  rw [row00019_keep_00539]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨539, by decide⟩ (by decide)

/-- Retained 4697 maps to original 4697; CSR exponent 1. -/
theorem row00019_keep_04697 : FullData.keep ⟨4697, by decide⟩ = ⟨4697, by decide⟩ := by
  decide +kernel

/-- Original 4697: p = 46381, raw root = 20158, raw block offset 97. -/
theorem row00019_ordinaryPrime_04697 :
    K28OrdinaryPresentation.ordinaryPrime ⟨4697, by decide⟩ =
      Elkies28.K28R023.datum082.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum082 ∈ Elkies28.K28C023.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨97, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum082 ∈ Elkies28.K28T00N002.rawData := by
    rw [Elkies28.K28T00N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (hc))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum082 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R023.datum082 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R023.datum082 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨4697, by decide⟩) =
    Elkies28.K28R023.datum082.primeIdeal
  rw [row00019_keep_04697]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4697, by decide⟩ (by decide)

/-- Retained 6423 maps to original 6423; CSR exponent 1. -/
theorem row00019_keep_06423 : FullData.keep ⟨6423, by decide⟩ = ⟨6423, by decide⟩ := by
  decide +kernel

/-- Original 6423: p = 64627, raw root = 4934, raw block offset 23. -/
theorem row00019_ordinaryPrime_06423 :
    K28OrdinaryPresentation.ordinaryPrime ⟨6423, by decide⟩ =
      Elkies28.K28R032.datum006.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28C032.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨23, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28T00N004.rawData := by
    rw [Elkies28.K28T00N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨6423, by decide⟩) =
    Elkies28.K28R032.datum006.primeIdeal
  rw [row00019_keep_06423]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6423, by decide⟩ (by decide)

/-- Retained 11115 maps to original 11115; CSR exponent 1. -/
theorem row00019_keep_11115 : FullData.keep ⟨11115, by decide⟩ = ⟨11115, by decide⟩ := by
  decide +kernel

/-- Original 11115: p = 117721, raw root = 39313, raw block offset 115. -/
theorem row00019_ordinaryPrime_11115 :
    K28OrdinaryPresentation.ordinaryPrime ⟨11115, by decide⟩ =
      Elkies28.K28R055.datum098.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28C055.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨115, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28T00N006.rawData := by
    rw [Elkies28.K28T00N006.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (hc))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28T01N000.rawData := by
    rw [Elkies28.K28T01N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h0)))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28R055.datum098 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨11115, by decide⟩) =
    Elkies28.K28R055.datum098.primeIdeal
  rw [row00019_keep_11115]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨11115, by decide⟩ (by decide)

/-- Retained 19461 maps to original 19461; CSR exponent 1. -/
theorem row00019_keep_19461 : FullData.keep ⟨19461, by decide⟩ = ⟨19461, by decide⟩ := by
  decide +kernel

/-- Original 19461: p = 218077, raw root = 11753, raw block offset 61. -/
theorem row00019_ordinaryPrime_19461 :
    K28OrdinaryPresentation.ordinaryPrime ⟨19461, by decide⟩ =
      Elkies28.K28Q005.datum044.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28C097.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨61, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28T00N012.rawData := by
    rw [Elkies28.K28T00N012.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28T01N001.rawData := by
    rw [Elkies28.K28T01N001.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q005.datum044 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1))))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨19461, by decide⟩) =
    Elkies28.K28Q005.datum044.primeIdeal
  rw [row00019_keep_19461]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨19461, by decide⟩ (by decide)

/-- Retained 26673 maps to original 26673; CSR exponent 1. -/
theorem row00019_keep_26673 : FullData.keep ⟨26673, by decide⟩ = ⟨26673, by decide⟩ := by
  decide +kernel

/-- Original 26673: p = 308569, raw root = 93190, raw block offset 73. -/
theorem row00019_ordinaryPrime_26673 :
    K28OrdinaryPresentation.ordinaryPrime ⟨26673, by decide⟩ =
      Elkies28.K28Q023.datum056.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28C133.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨73, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28T00N016.rawData := by
    rw [Elkies28.K28T00N016.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (hc))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h0))))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨26673, by decide⟩) =
    Elkies28.K28Q023.datum056.primeIdeal
  rw [row00019_keep_26673]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨26673, by decide⟩ (by decide)

/-- Retained 32948 maps to original 32948; CSR exponent 1. -/
theorem row00019_keep_32948 : FullData.keep ⟨32948, by decide⟩ = ⟨32948, by decide⟩ := by
  decide +kernel

/-- Original 32948: p = 389569, raw root = 129745, raw block offset 148. -/
theorem row00019_ordinaryPrime_32948 :
    K28OrdinaryPresentation.ordinaryPrime ⟨32948, by decide⟩ =
      Elkies28.K28Q038.datum331.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28C164.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨148, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28T00N020.rawData := by
    rw [Elkies28.K28T00N020.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc)))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28T01N002.rawData := by
    rw [Elkies28.K28T01N002.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Q038.datum331 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨32948, by decide⟩) =
    Elkies28.K28Q038.datum331.primeIdeal
  rw [row00019_keep_32948]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨32948, by decide⟩ (by decide)

/-- Retained 55104 maps to original 55119; CSR exponent 1. -/
theorem row00019_keep_55104 : FullData.keep ⟨55104, by decide⟩ = ⟨55119, by decide⟩ := by
  decide +kernel

/-- Original 55119: p = 683489, raw root = 638327, raw block offset 119. -/
theorem row00019_ordinaryPrime_55104 :
    K28OrdinaryPresentation.ordinaryPrime ⟨55104, by decide⟩ =
      Elkies28.K28Z007.datum702.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum702 ∈ Elkies28.K28C275.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨119, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum702 ∈ Elkies28.K28T00N034.rawData := by
    rw [Elkies28.K28T00N034.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hc))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum702 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h0)))))))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum702 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum702 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨55104, by decide⟩) =
    Elkies28.K28Z007.datum702.primeIdeal
  rw [row00019_keep_55104]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨55119, by decide⟩ (by decide)

/-- Retained 62465 maps to original 62503; CSR exponent 1. -/
theorem row00019_keep_62465 : FullData.keep ⟨62465, by decide⟩ = ⟨62503, by decide⟩ := by
  decide +kernel

/-- Original 62503: p = 783257, raw root = 181481, raw block offset 103. -/
theorem row00019_ordinaryPrime_62465 :
    K28OrdinaryPresentation.ordinaryPrime ⟨62465, by decide⟩ =
      Elkies28.K28Z015.datum086.primeIdeal := by
  have hc : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28C312.rawData := by
    apply List.mem_iff_getElem.mpr
    exact ⟨103, by decide, rfl⟩
  have h0 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28T00N039.rawData := by
    rw [Elkies28.K28T00N039.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hc))))))))
  have h1 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28T01N004.rawData := by
    rw [Elkies28.K28T01N004.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inr (h0))
  have h2 : Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28OrdinaryPresentation.rawData := by
    change Elkies28.K28Column.ofDatum Elkies28.K28Z015.datum086 ∈ Elkies28.K28T02N000.rawData
    rw [Elkies28.K28T02N000.rawData]
    simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h1)))))
  change K28OrdinaryPresentation.rawPrime (FullData.keep ⟨62465, by decide⟩) =
    Elkies28.K28Z015.datum086.primeIdeal
  rw [row00019_keep_62465]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨62503, by decide⟩ (by decide)

end
end Elkies28.NonScalar.GeneratedLookup.Pilot000020
