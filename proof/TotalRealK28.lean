/-
# Total reality of the K28 cubic field

Extension file for `.ultramath/smx3h3iol/m4/K28Cubic.lean` (imported unchanged): it proves
`NumberField.IsTotallyReal K28Cubic.K`.

The argument is an embedding count; no factorization of `h` over `ℝ` is used:

* every real root `r` of the monic model `h` gives a ring hom `K →+* ℝ` (`AdjoinRoot.lift`),
  hence a complex embedding `K →+* ℂ` whose values are real numbers;
* distinct real roots give distinct complex embeddings (evaluate at the root of `h`);
* `K = AdjoinRoot hQ` is a number field of degree 3, hence has exactly 3 complex embeddings
  (`NumberField.Embeddings.card`);
* so the three real embeddings exhaust all complex embeddings; each is fixed by complex
  conjugation, i.e. `NumberField.IsTotallyReal K`.
-/
import K28Cubic

open Polynomial NumberField
open K28Cubic

namespace K28TotallyReal

/-! ## 1. The real model `hR` is the image of the integer model `h` -/

theorem hR_eq_map : hR = h.map (algebraMap ℤ ℝ) := by
  simp [hR, h]

theorem hQ_map_eq_hR : hQ.map (algebraMap ℚ ℝ) = hR := by
  have hcomp : (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ :=
    (IsScalarTower.algebraMap_eq ℤ ℚ ℝ).symm
  have : hQ.map (algebraMap ℚ ℝ) = h.map (algebraMap ℤ ℝ) := by
    simp only [hQ, Polynomial.map_map, hcomp]
  rw [this, ← hR_eq_map]

/-- A real root of `h` is a root of `hQ` after scalar extension to `ℝ`. -/
theorem eval₂_hQ_eq_zero {r : ℝ} (hr : hR.eval r = 0) :
    hQ.eval₂ (algebraMap ℚ ℝ) r = 0 := by
  rw [Polynomial.eval₂_eq_eval_map, hQ_map_eq_hR]
  exact hr

/-! ## 2. Real roots give real embeddings, hence complex embeddings -/

/-- The ring hom `K = ℚ[x]/(hQ) → ℝ` attached to a real root `r` of `h`. -/
noncomputable def realEmb (r : ℝ) (hr : hR.eval r = 0) : K →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) r (eval₂_hQ_eq_zero hr)

theorem realEmb_root (r : ℝ) (hr : hR.eval r = 0) :
    realEmb r hr (AdjoinRoot.root hQ) = r :=
  AdjoinRoot.lift_root _

/-- The same root, seen as a complex embedding. -/
noncomputable def cplxEmb (r : ℝ) (hr : hR.eval r = 0) : K →+* ℂ :=
  (algebraMap ℝ ℂ).comp (realEmb r hr)

theorem cplxEmb_root (r : ℝ) (hr : hR.eval r = 0) :
    cplxEmb r hr (AdjoinRoot.root hQ) = (r : ℂ) := by
  simp [cplxEmb, realEmb_root r hr]

theorem cplxEmb_injective {r s : ℝ} (hr : hR.eval r = 0) (hs : hR.eval s = 0)
    (h : cplxEmb r hr = cplxEmb s hs) : r = s := by
  have h' := RingHom.congr_fun h (AdjoinRoot.root hQ)
  simp only [cplxEmb_root] at h'
  exact Complex.ofReal_injective h'

theorem cplxEmb_ne {r s : ℝ} (hr : hR.eval r = 0) (hs : hR.eval s = 0) (hne : r ≠ s) :
    cplxEmb r hr ≠ cplxEmb s hs :=
  fun h => hne (cplxEmb_injective hr hs h)

/-- For every embedding `K →+* ℂ`, the image of the root of `h` is real. -/
theorem cplxEmb_card : Fintype.card (K →+* ℂ) = 3 := by
  rw [NumberField.Embeddings.card K ℂ, finrank_K]

/-! ## 3. The three real roots exhaust all complex embeddings -/

theorem eq_cplxEmb_of_embedding (φ : K →+* ℂ) :
    ∃ (r : ℝ) (hr : hR.eval r = 0), φ = cplxEmb r hr := by
  classical
  obtain ⟨r1, r2, r3, h12, h23, h1z, h2z, h3z⟩ := hR_three_roots
  have hne12 : cplxEmb r1 h1z ≠ cplxEmb r2 h2z := cplxEmb_ne h1z h2z (ne_of_lt h12)
  have hne13 : cplxEmb r1 h1z ≠ cplxEmb r3 h3z := cplxEmb_ne h1z h3z (by linarith)
  have hne23 : cplxEmb r2 h2z ≠ cplxEmb r3 h3z := cplxEmb_ne h2z h3z (ne_of_lt h23)
  have hcard :
      ({cplxEmb r1 h1z, cplxEmb r2 h2z, cplxEmb r3 h3z} : Finset (K →+* ℂ)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
      Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
  have huniv : ({cplxEmb r1 h1z, cplxEmb r2 h2z, cplxEmb r3 h3z} : Finset (K →+* ℂ))
      = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, cplxEmb_card])
  have hmem : φ ∈ ({cplxEmb r1 h1z, cplxEmb r2 h2z, cplxEmb r3 h3z} : Finset (K →+* ℂ)) := by
    rw [huniv]
    exact Finset.mem_univ φ
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h
  · exact ⟨r1, h1z, h⟩
  · exact ⟨r2, h2z, h⟩
  · exact ⟨r3, h3z, h⟩

/-- Every complex embedding of `K` is real. -/
theorem cplxEmb_isReal (r : ℝ) (hr : hR.eval r = 0) :
    NumberField.ComplexEmbedding.IsReal (cplxEmb r hr) := by
  rw [NumberField.ComplexEmbedding.isReal_iff]
  refine RingHom.ext fun x => ?_
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
  simp only [cplxEmb, RingHom.coe_comp, Function.comp_apply]
  simp

theorem embedding_isReal (φ : K →+* ℂ) : NumberField.ComplexEmbedding.IsReal φ := by
  obtain ⟨r, hr, rfl⟩ := eq_cplxEmb_of_embedding φ
  exact cplxEmb_isReal r hr

/-! ## 4. Main result: `K28` is totally real -/

/-- **Every root of the KSW model `hQ` in `ℂ` is a real root of `h`.**

This is the root dictionary in the direction "complex root of `hQ` ↦ real root of `h`": it uses
only `AdjoinRoot.lift` plus the exhaustion of embeddings above, and is the form downstream
arguments (Selmer group of the curve, Kummer/`μ_3`-descent) can consume. -/
theorem complex_root_real {z : ℂ} (hz : hQ.eval₂ (algebraMap ℚ ℂ) z = 0) :
    ∃ r : ℝ, hR.eval r = 0 ∧ z = (r : ℂ) := by
  let φ : K →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) z hz
  have hφ : φ (AdjoinRoot.root hQ) = z := AdjoinRoot.lift_root hz
  obtain ⟨r, hr, heq⟩ := eq_cplxEmb_of_embedding φ
  exact ⟨r, hr, by rw [← hφ, heq, cplxEmb_root r hr]⟩

/-- The image of the root of `h` under any complex embedding is a real root of `h`. -/
theorem exists_root_eq_embedding_root (φ : K →+* ℂ) :
    ∃ r : ℝ, hR.eval r = 0 ∧ φ (AdjoinRoot.root hQ) = (r : ℂ) := by
  obtain ⟨r, hr, heq⟩ := eq_cplxEmb_of_embedding φ
  exact ⟨r, hr, by rw [heq, cplxEmb_root r hr]⟩

instance instIsTotallyReal : NumberField.IsTotallyReal K :=
  ⟨fun _ => NumberField.InfinitePlace.isReal_iff.mpr (embedding_isReal _)⟩

theorem nrComplexPlaces_eq_zero : InfinitePlace.nrComplexPlaces K = 0 :=
  NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K

theorem nrRealPlaces_eq_three : InfinitePlace.nrRealPlaces K = 3 := by
  rw [← NumberField.IsTotallyReal.finrank K, finrank_K]

theorem finrank_eq_nrRealPlaces : Module.finrank ℚ K = InfinitePlace.nrRealPlaces K :=
  NumberField.IsTotallyReal.finrank K

/-- `K` has exactly three infinite places (all real). -/
theorem card_infinitePlace_eq_three : Fintype.card (InfinitePlace K) = 3 := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrRealPlaces_eq_three,
    nrComplexPlaces_eq_zero]

end K28TotallyReal
