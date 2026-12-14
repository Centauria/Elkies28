-- Generated independently by scripts/non-scalar/generate_lookup.py; do not edit.
-- Special raw columns 0 through 14; coordinates are zero-based.
import K28RawPrimeLookupFinal

namespace Elkies28.NonScalar.GeneratedLookup.SpecialRows

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Retained 0 maps to original 0; special raw column. -/
theorem keep_00000 : FullData.keep ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
  decide +kernel

/-- Original 0: p = 2, raw root = special, raw block offset 0. -/
theorem ordinaryPrime_00000 :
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
  rw [keep_00000]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨0, by decide⟩ (by decide)

/-- Retained 1 maps to original 1; special raw column. -/
theorem keep_00001 : FullData.keep ⟨1, by decide⟩ = ⟨1, by decide⟩ := by
  decide +kernel

/-- Original 1: p = 2, raw root = special, raw block offset 1. -/
theorem ordinaryPrime_00001 :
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
  rw [keep_00001]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨1, by decide⟩ (by decide)

/-- Retained 2 maps to original 2; special raw column. -/
theorem keep_00002 : FullData.keep ⟨2, by decide⟩ = ⟨2, by decide⟩ := by
  decide +kernel

/-- Original 2: p = 3, raw root = special, raw block offset 2. -/
theorem ordinaryPrime_00002 :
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
  rw [keep_00002]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨2, by decide⟩ (by decide)

/-- Retained 3 maps to original 3; special raw column. -/
theorem keep_00003 : FullData.keep ⟨3, by decide⟩ = ⟨3, by decide⟩ := by
  decide +kernel

/-- Original 3: p = 3, raw root = special, raw block offset 3. -/
theorem ordinaryPrime_00003 :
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
  rw [keep_00003]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨3, by decide⟩ (by decide)

/-- Retained 4 maps to original 4; special raw column. -/
theorem keep_00004 : FullData.keep ⟨4, by decide⟩ = ⟨4, by decide⟩ := by
  decide +kernel

/-- Original 4: p = 3, raw root = special, raw block offset 4. -/
theorem ordinaryPrime_00004 :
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
  rw [keep_00004]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨4, by decide⟩ (by decide)

/-- Retained 5 maps to original 5; special raw column. -/
theorem keep_00005 : FullData.keep ⟨5, by decide⟩ = ⟨5, by decide⟩ := by
  decide +kernel

/-- Original 5: p = 5, raw root = special, raw block offset 5. -/
theorem ordinaryPrime_00005 :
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
  rw [keep_00005]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨5, by decide⟩ (by decide)

/-- Retained 6 maps to original 6; special raw column. -/
theorem keep_00006 : FullData.keep ⟨6, by decide⟩ = ⟨6, by decide⟩ := by
  decide +kernel

/-- Original 6: p = 5, raw root = special, raw block offset 6. -/
theorem ordinaryPrime_00006 :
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
  rw [keep_00006]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨6, by decide⟩ (by decide)

/-- Retained 7 maps to original 7; special raw column. -/
theorem keep_00007 : FullData.keep ⟨7, by decide⟩ = ⟨7, by decide⟩ := by
  decide +kernel

/-- Original 7: p = 5, raw root = special, raw block offset 7. -/
theorem ordinaryPrime_00007 :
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
  rw [keep_00007]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨7, by decide⟩ (by decide)

/-- Retained 8 maps to original 8; special raw column. -/
theorem keep_00008 : FullData.keep ⟨8, by decide⟩ = ⟨8, by decide⟩ := by
  decide +kernel

/-- Original 8: p = 7, raw root = special, raw block offset 8. -/
theorem ordinaryPrime_00008 :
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
  rw [keep_00008]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨8, by decide⟩ (by decide)

/-- Retained 9 maps to original 9; special raw column. -/
theorem keep_00009 : FullData.keep ⟨9, by decide⟩ = ⟨9, by decide⟩ := by
  decide +kernel

/-- Original 9: p = 11, raw root = special, raw block offset 9. -/
theorem ordinaryPrime_00009 :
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
  rw [keep_00009]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨9, by decide⟩ (by decide)

/-- Retained 10 maps to original 10; special raw column. -/
theorem keep_00010 : FullData.keep ⟨10, by decide⟩ = ⟨10, by decide⟩ := by
  decide +kernel

/-- Original 10: p = 13, raw root = special, raw block offset 10. -/
theorem ordinaryPrime_00010 :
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
  rw [keep_00010]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨10, by decide⟩ (by decide)

/-- Retained 11 maps to original 11; special raw column. -/
theorem keep_00011 : FullData.keep ⟨11, by decide⟩ = ⟨11, by decide⟩ := by
  decide +kernel

/-- Original 11: p = 17, raw root = special, raw block offset 11. -/
theorem ordinaryPrime_00011 :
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
  rw [keep_00011]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨11, by decide⟩ (by decide)

/-- Retained 12 maps to original 12; special raw column. -/
theorem keep_00012 : FullData.keep ⟨12, by decide⟩ = ⟨12, by decide⟩ := by
  decide +kernel

/-- Original 12: p = 17, raw root = special, raw block offset 12. -/
theorem ordinaryPrime_00012 :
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
  rw [keep_00012]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨12, by decide⟩ (by decide)

/-- Retained 13 maps to original 13; special raw column. -/
theorem keep_00013 : FullData.keep ⟨13, by decide⟩ = ⟨13, by decide⟩ := by
  decide +kernel

/-- Original 13: p = 19, raw root = special, raw block offset 13. -/
theorem ordinaryPrime_00013 :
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
  rw [keep_00013]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨13, by decide⟩ (by decide)

/-- Retained 14 maps to original 14; special raw column. -/
theorem keep_00014 : FullData.keep ⟨14, by decide⟩ = ⟨14, by decide⟩ := by
  decide +kernel

/-- Original 14: p = 19, raw root = special, raw block offset 14. -/
theorem ordinaryPrime_00014 :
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
  rw [keep_00014]
  exact Elkies28.K28RawPrimeLookup.rawPrime_of_mem h2 ⟨14, by decide⟩ (by decide)

end
end Elkies28.NonScalar.GeneratedLookup.SpecialRows
