import K28QuadraticBackward

open scoped NumberField Classical
open New NumberField IsDedekindDomain QuotientGroup

noncomputable section

namespace K28Backward

/-- An ideal-class character cuts out a character unramified at every real place as well:
use one prescribed sign and the complete principal-idele sign law. -/
lemma galoisQZOfClassCharacter_complexConj {K : Type} [Field K] [EmbeddedNumberField K]
    (κ : ClassGroup (𝓞 K) →* Multiplicative New.QZ)
    {c : Gal(New.Ω/K)} (hc : New.IsComplexConj c) :
    (galoisQZOfClassCharacter κ : Gal(New.Ω/K) → New.QZ) c = 0 := by
  classical
  obtain ⟨j, hj⟩ := hc
  by_contra hne
  let φ : K →+* ℝ := (Cohomology.isReal_comp_algebraMap (K := K) hj).embedding
  have hcomp : j.comp (algebraMap K New.Ω) = Complex.ofRealHom.comp φ := by
    ext y
    exact (Cohomology.isReal_comp_algebraMap (K := K) hj).coe_embedding_apply y |>.symm
  let v : InfinitePlace K := InfinitePlace.mk (j.comp (algebraMap K New.Ω))
  have hv : v.IsReal := InfinitePlace.isReal_mk_iff.mpr
    (Cohomology.isReal_comp_algebraMap (K := K) hj)
  have hrv : (InfinitePlace.isReal_iff.1 hv).embedding = φ := by
    ext y
    apply Complex.ofReal_injective
    change (((InfinitePlace.isReal_iff.1 hv).embedding y : ℝ) : ℂ) = (φ y : ℂ)
    rw [ComplexEmbedding.IsReal.coe_embedding_apply (InfinitePlace.isReal_iff.1 hv)]
    rw [InfinitePlace.embedding_mk_eq_of_isReal
      (Cohomology.isReal_comp_algebraMap (K := K) hj)]
    exact RingHom.congr_fun hcomp y
  let ε : (K →+* ℝ) → ℝ := fun ψ ↦ if ψ = φ then -1 else 1
  obtain ⟨x, hx⟩ := New.exists_real_sign K ε (fun ψ ↦ by
    dsimp only [ε]
    split_ifs <;> simp)
  have hxneg : φ x.val < 0 := by
    have h := hx φ
    dsimp only [ε] at h
    simp only [ite_true, neg_mul, one_mul] at h
    linarith
  have hxpos (ψ : K →+* ℝ) (hψ : ψ ≠ φ) : 0 < ψ x.val := by
    have h := hx ψ
    dsimp only [ε] at h
    simp only [if_neg hψ, one_mul] at h
    exact h
  let F : InfinitePlace K → New.QZ := fun w ↦
    if ∃ (hw : w.IsReal), ((InfinitePlace.isReal_iff.1 hw).embedding x.val < 0) ∧
        ∃ (c' : Gal(New.Ω/K)) (j' : New.Ω →+* ℂ),
          (∀ y : New.Ω, j' (c' • y) = star (j' y)) ∧
          j'.comp (algebraMap K New.Ω) =
            Complex.ofRealHom.comp ((InfinitePlace.isReal_iff.1 hw).embedding) ∧
          (galoisQZOfClassCharacter κ : Gal(New.Ω/K) → New.QZ) c' ≠ 0
      then New.QZ.ofZMod 2 1 else 0
  have hsign := New.abelianLift_artinMap_principalIdele_eq_sign K
    (galoisQZOfClassCharacter κ) x
  rw [galoisQZOfClassCharacter_principal κ x] at hsign
  change (0 : New.QZ) = ∑ w, F w at hsign
  have hFv : F v = New.QZ.ofZMod 2 1 := by
    apply if_pos
    refine ⟨hv, ?_, c, j, hj, ?_, hne⟩
    · exact hrv.symm ▸ hxneg
    · rwa [hrv, hcomp]
  have hF (w : InfinitePlace K) : F w = if w = v then New.QZ.ofZMod 2 1 else 0 := by
    by_cases hwv : w = v
    · subst w
      rw [hFv]
      simp
    · rw [if_neg hwv]
      apply if_neg
      rintro ⟨hw, hxw, c', j', hj', hjw, hχ⟩
      apply hwv
      have hrw : (InfinitePlace.isReal_iff.1 hw).embedding = φ := by
        by_contra hne'
        exact (not_lt_of_gt (hxpos _ hne')) hxw
      have hw_emb : w.embedding = Complex.ofRealHom.comp φ := by
        calc
          w.embedding = Complex.ofRealHom.comp ((InfinitePlace.isReal_iff.1 hw).embedding) := by
            ext y
            exact (ComplexEmbedding.IsReal.coe_embedding_apply
              (InfinitePlace.isReal_iff.1 hw) y).symm
          _ = Complex.ofRealHom.comp φ := by rw [hrw]
      rw [← InfinitePlace.mk_embedding w, hw_emb]
      exact congrArg InfinitePlace.mk hcomp.symm
  have hsum : (∑ w, F w) = New.QZ.ofZMod 2 1 := by
    calc
      (∑ w, F w) = ∑ w, (if w = v then New.QZ.ofZMod 2 1 else 0) :=
        Finset.sum_congr rfl fun w _ ↦ hF w
      _ = New.QZ.ofZMod 2 1 := by simp
  rw [hsum] at hsign
  have hhalf : New.QZ.ofZMod 2 (1 : ZMod 2) ≠ 0 := by
    intro hzero
    have := New.QZ.ofZMod_injective (n := 2) (hzero.trans (map_zero _).symm)
    exact one_ne_zero this
  exact hhalf hsign.symm

#check @galoisQZOfClassCharacter_complexConj

end K28Backward
