import GlobalNormWitness

set_option maxHeartbeats 1000000

open Polynomial WeierstrassCurve IsDedekindDomain

namespace Elkies28.RealDescent

/-- The sign of a nonzero real number, valued in the two-element group. -/
noncomputable def signUnit : ℝˣ →* Multiplicative (ZMod 2) where
  toFun u := if 0 < (u : ℝ) then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' u v := by
    by_cases hu : 0 < (u : ℝ) <;> by_cases hv : 0 < (v : ℝ)
    · have h : 0 < ((u * v : ℝˣ) : ℝ) := by exact mul_pos hu hv
      simp [hu, hv, h]
    · have hv' : (v : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hv) v.ne_zero
      have h : ((u * v : ℝˣ) : ℝ) < 0 := mul_neg_of_pos_of_neg hu hv'
      change (u : ℝ) * (v : ℝ) < 0 at h
      simp only [Units.val_mul, hu, hv, ↓reduceIte]
      rw [if_neg h.not_gt]
      simp
    · have hu' : (u : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hu) u.ne_zero
      have h : ((u * v : ℝˣ) : ℝ) < 0 := mul_neg_of_neg_of_pos hu' hv
      change (u : ℝ) * (v : ℝ) < 0 at h
      simp only [Units.val_mul, hu, hv, ↓reduceIte]
      rw [if_neg h.not_gt]
      simp
    · have hu' : (u : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hu) u.ne_zero
      have hv' : (v : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hv) v.ne_zero
      have h : 0 < ((u * v : ℝˣ) : ℝ) := mul_pos_of_neg_of_neg hu' hv'
      change 0 < (u : ℝ) * (v : ℝ) at h
      simp only [Units.val_mul, hu, hv, ↓reduceIte]
      rw [if_pos h]
      apply Multiplicative.toAdd.injective
      decide

/-- Any character into the two-element group descends to square classes. -/
noncomputable def squareCharacter {K : Type*} [Field K]
    (χ : Kˣ →* Multiplicative (ZMod 2)) : Units.modPow K 2 →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift _ χ (by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, pow_two]
    change (Multiplicative.toAdd (χ u)) + (Multiplicative.toAdd (χ u)) = 0
    exact (show ∀ z : ZMod 2, z + z = 0 from by decide) _)

/-- The sign character attached to a real embedding of a field. -/
noncomputable def embeddingSign {K : Type*} [Field K] (σ : K →+* ℝ) :
    Units.modPow K 2 →* Multiplicative (ZMod 2) :=
  squareCharacter (signUnit.comp (Units.map σ.toMonoidHom))

@[simp] lemma embeddingSign_mk {K : Type*} [Field K] (σ : K →+* ℝ) (u : Kˣ) :
    embeddingSign σ (QuotientGroup.mk u) = signUnit (Units.map σ.toMonoidHom u) := rfl

end Elkies28.RealDescent

namespace Elkies28.RealDescent

open Elkies28.DerivativeWitness

noncomputable section ThreeRoots

/-- The real embedding of a root field determined by a real root of its defining polynomial. -/
noncomputable def rootEmb (f : ℚ[X]) (r : ℝ)
    (hr : f.eval₂ (algebraMap ℚ ℝ) r = 0) : AdjoinRoot f →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) r hr

@[simp] lemma rootEmb_root (f : ℚ[X]) (r : ℝ)
    (hr : f.eval₂ (algebraMap ℚ ℝ) r = 0) :
    rootEmb f r hr (AdjoinRoot.root f) = r :=
  AdjoinRoot.lift_root hr

/-- Ordered real roots of a cubic determine its evaluation factorization over `ℝ`. -/
lemma eval_eq_three_factors {f : ℚ[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (h₂ : f.eval₂ (algebraMap ℚ ℝ) r₂ = 0)
    (h₃ : f.eval₂ (algebraMap ℚ ℝ) r₃ = 0) (x : ℝ) :
    f.eval₂ (algebraMap ℚ ℝ) x = (x - r₁) * (x - r₂) * (x - r₃) := by
  classical
  let p := f.map (algebraMap ℚ ℝ)
  let S : Finset ℝ := {r₁, r₂, r₃}
  have hn13 : r₁ ≠ r₃ := by linarith
  have hcard : S.card = 3 := by
    simp [S, h₁₂.ne, h₂₃.ne, hn13, h₁₂.ne', h₂₃.ne', hn13.symm]
  have hp0 : p ≠ 0 := (hf.map (algebraMap ℚ ℝ)).ne_zero
  have hpdeg : p.natDegree = 3 := by simpa [p] using hdeg
  have hroots : p.roots = S.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₁
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₂
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₃
    · omega
    · exact hp0
  have hs : p.Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots, hpdeg]
    change S.card = 3
    exact hcard
  have he := hs.eval_eq_prod_roots_of_monic (hf.map (algebraMap ℚ ℝ)) x
  rw [hroots] at he
  simpa [p, S, Polynomial.eval₂_eq_eval_map, h₁₂.ne, h₂₃.ne, hn13,
    h₁₂.ne', h₂₃.ne', hn13.symm, mul_assoc] using he

/-- The square of the derivative has the alternating signs forced by three ordered roots. -/
lemma derivative_signs_at_three_roots {f : ℚ[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (h₂ : f.eval₂ (algebraMap ℚ ℝ) r₂ = 0)
    (h₃ : f.eval₂ (algebraMap ℚ ℝ) r₃ = 0) :
    f.derivative.eval₂ (algebraMap ℚ ℝ) r₂ < 0 ∧
      0 < f.derivative.eval₂ (algebraMap ℚ ℝ) r₃ := by
  classical
  let p := f.map (algebraMap ℚ ℝ)
  let S : Finset ℝ := {r₁, r₂, r₃}
  have hn13 : r₁ ≠ r₃ := by linarith
  have hcard : S.card = 3 := by
    simp [S, h₁₂.ne, h₂₃.ne, hn13, h₁₂.ne', h₂₃.ne', hn13.symm]
  have hp0 : p ≠ 0 := (hf.map (algebraMap ℚ ℝ)).ne_zero
  have hpdeg : p.natDegree = 3 := by simpa [p] using hdeg
  have hroots : p.roots = S.val := by
    apply Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
    · intro z hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₁
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₂
      · simpa [p, Polynomial.eval₂_eq_eval_map] using h₃
    · omega
    · exact hp0
  have hs : p.Splits := by
    rw [Polynomial.splits_iff_card_roots, hroots, hpdeg]
    change S.card = 3
    exact hcard
  have hmem₂ : r₂ ∈ p.roots := by rw [hroots]; simp [S]
  have hmem₃ : r₃ ∈ p.roots := by rw [hroots]; simp [S]
  have hd₂ := hs.eval_root_derivative (hf.map (algebraMap ℚ ℝ)) hmem₂
  have hd₃ := hs.eval_root_derivative (hf.map (algebraMap ℚ ℝ)) hmem₃
  rw [hroots] at hd₂ hd₃
  have he₂ : p.derivative.eval r₂ = (r₂ - r₁) * (r₂ - r₃) := by
    simpa [S, h₁₂.ne, h₂₃.ne, hn13, h₁₂.ne', h₂₃.ne', hn13.symm] using hd₂
  have he₃ : p.derivative.eval r₃ = (r₃ - r₁) * (r₃ - r₂) := by
    simpa [S, h₁₂.ne, h₂₃.ne, hn13, h₁₂.ne', h₂₃.ne', hn13.symm] using hd₃
  constructor
  · rw [Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map]
    change p.derivative.eval r₂ < 0
    rw [he₂]
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map]
    change 0 < p.derivative.eval r₃
    rw [he₃]
    exact mul_pos (by linarith) (by linarith)

end ThreeRoots

end Elkies28.RealDescent

namespace Elkies28.RealDescent

open Elkies28.DerivativeWitness

/-- Three ordered real roots of the actual normalized Elkies right-hand-side cubic,
transported from the pinned K28 root brackets by the genuine affine change of coordinates. -/
theorem e28_three_real_roots :
    ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) r₁ = 0 ∧
      ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) r₂ = 0 ∧
      ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) r₃ = 0 := by
  obtain ⟨t₁, t₂, t₃, h₁₂, h₂₃, h₁, h₂, h₃⟩ := K28Cubic.hR_three_roots
  have hr (t : ℝ) (ht : K28Cubic.hR.eval t = 0) :
      ElkiesDescent.e28Normal.f.eval₂ (algebraMap ℚ ℝ) ((1 - 3 * t) / 4) = 0 := by
    change K28NormForm.cubicX.eval₂ (algebraMap ℚ ℝ) ((1 - 3 * t) / 4) = 0
    apply K28NormForm.isRoot_cubicX
    rw [← K28NormForm.eval₂_hQ_eq]
    exact K28TotallyReal.eval₂_hQ_eq_zero ht
  refine ⟨(1 - 3 * t₃) / 4, (1 - 3 * t₂) / 4, (1 - 3 * t₁) / 4,
    by nlinarith, by nlinarith, hr t₃ h₃, hr t₂ h₂, hr t₁ h₁⟩

@[simp] lemma rootEmb_derivRoot (W : Affine ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    [Fact (Irreducible W.f)] (r : ℝ) (hr : W.f.eval₂ (algebraMap ℚ ℝ) r = 0) :
    rootEmb W.f r hr (derivRoot W) = W.f.derivative.eval₂ (algebraMap ℚ ℝ) r := by
  simp [rootEmb, derivRoot, WeierstrassCurve.Affine.derivative_f,
    WeierstrassCurve.Affine.eval_f, AdjoinRoot.lift_root, map_ofNat]
  ring

/-- If `r₂ < r₃` are the middle and largest roots of a monic cubic with a third
smaller real root, every rational point on `y²=f(x)` has `(x-r₂)(x-r₃)>0`. -/
lemma point_pair_pos {f : ℚ[X]} (hf : f.Monic) (hdeg : f.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (h₁ : f.eval₂ (algebraMap ℚ ℝ) r₁ = 0)
    (h₂ : f.eval₂ (algebraMap ℚ ℝ) r₂ = 0)
    (h₃ : f.eval₂ (algebraMap ℚ ℝ) r₃ = 0)
    {x y : ℚ} (hxy : f.eval x = y ^ 2) (hx : f.eval x ≠ 0) :
    0 < ((x : ℝ) - r₂) * ((x : ℝ) - r₃) := by
  have hr₂ : (x : ℝ) ≠ r₂ := by
    intro he
    have hz : f.eval₂ (algebraMap ℚ ℝ) (x : ℝ) = 0 := by rw [he]; exact h₂
    apply hx
    apply (algebraMap ℚ ℝ).injective
    rw [map_zero, ← Polynomial.eval₂_at_apply]
    exact hz
  have hr₃ : (x : ℝ) ≠ r₃ := by
    intro he
    have hz : f.eval₂ (algebraMap ℚ ℝ) (x : ℝ) = 0 := by rw [he]; exact h₃
    apply hx
    apply (algebraMap ℚ ℝ).injective
    rw [map_zero, ← Polynomial.eval₂_at_apply]
    exact hz
  have hq : ((x : ℝ) - r₂) * ((x : ℝ) - r₃) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hr₂) (sub_ne_zero.mpr hr₃)
  by_contra hpos
  have hqlt : ((x : ℝ) - r₂) * ((x : ℝ) - r₃) < 0 :=
    lt_of_le_of_ne (le_of_not_gt hpos) hq
  have hxyR : f.eval₂ (algebraMap ℚ ℝ) (x : ℝ) = (y : ℝ) ^ 2 := by
    change f.eval₂ (algebraMap ℚ ℝ) (algebraMap ℚ ℝ x) = (y : ℝ) ^ 2
    rw [Polynomial.eval₂_at_apply, hxy, map_pow]
    norm_cast
  have hfac := eval_eq_three_factors hf hdeg h₁₂ h₂₃ h₁ h₂ h₃ (x : ℝ)
  rcases mul_neg_iff.mp hqlt with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hfa : f.eval₂ (algebraMap ℚ ℝ) (x : ℝ) < 0 := by
      rw [hfac, mul_assoc]
      exact mul_neg_of_pos_of_neg (by linarith) hqlt
    rw [hxyR] at hfa
    exact (not_lt_of_ge (sq_nonneg (y : ℝ))) hfa
  · linarith

end Elkies28.RealDescent

namespace Elkies28.RealDescent

open Elkies28.DerivativeWitness Elkies28.NormalFactor NumberField

/-- Product of the sign characters at two real embeddings. -/
noncomputable def embeddingPairSign {K : Type*} [Field K] (σ₂ σ₃ : K →+* ℝ) :
    Units.modPow K 2 →* Multiplicative (ZMod 2) :=
  squareCharacter (signUnit.comp ((Units.map σ₂.toMonoidHom) * (Units.map σ₃.toMonoidHom)))

@[simp] lemma embeddingPairSign_mk {K : Type*} [Field K] (σ₂ σ₃ : K →+* ℝ) (u : Kˣ) :
    embeddingPairSign σ₂ σ₃ (QuotientGroup.mk u) =
      (if 0 < σ₂ (u : K) * σ₃ (u : K) then 1 else Multiplicative.ofAdd 1) := by
  rfl

/-- The actual paired real sign functional on `NormSel`. -/
noncomputable def normSignFunctional
    [Fact (Irreducible ElkiesDescent.e28Normal.f)]
    (σ₂ σ₃ : AdjoinRoot ElkiesDescent.e28Normal.f →+* ℝ) :
    Elkies28.E28Norm.NormSel →ₗ[ZMod 2] ZMod 2 :=
  letI : Module (ZMod 2) Elkies28.E28Norm.NormSel :=
    Elkies28.KummerNorm.normRestrictedZMod2Module
      (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
      (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))
  AddMonoidHom.toZModLinearMap 2
    (((embeddingPairSign (K := AdjoinRoot ElkiesDescent.e28Normal.f) σ₂ σ₃).comp
      (Subgroup.subtype
      (Elkies28.KummerNorm.NormRestrictedSelmer
        (W := ElkiesDescent.e28Normal) (R := 𝓞 ℚ)
        (ElkiesDescent.e28Normal.badPrimes (𝓞 ℚ))))).toAdditive)

/-- The preferred projection fixes the normalized derivative. -/
lemma projFactor_normalizedDeriv (W : Affine ℚ) [W.IsElliptic] [W.IsCharNeTwoNF]
    [hf : Fact (Irreducible W.f)] :
    AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f (factor W hf.out) (normalizedDeriv W) =
      normalizedDeriv W := by
  refine AdjoinRoot.induction_on W.f
    (C := fun z => AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f (factor W hf.out) z = z)
    (normalizedDeriv W) ?_
  intro q
  rw [AdjoinRoot.projFactor_mk]

/-- The normalized derivative realized directly in the actual `NormSel`, rather
than merely in the one-factor interface. -/
noncomputable def derivativeNormClass : Elkies28.E28Norm.NormSel :=
  let W := ElkiesDescent.e28Normal
  let S := W.badPrimes (𝓞 ℚ)
  letI : Fact (Irreducible W.f) := ⟨Elkies28.E28Norm.e28Normal_f_irreducible⟩
  let p : W.f.Factors := factor W Elkies28.E28Norm.e28Normal_f_irreducible
  letI : IsDedekindDomain (W.ringOfIntegersFactor (𝓞 ℚ) p) :=
    W.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ) p
  letI : IsFractionRing (W.ringOfIntegersFactor (𝓞 ℚ) p)
      (AdjoinRoot (p : ℚ[X])) := W.isFractionRing_ringOfIntegersFactor (𝓞 ℚ) p
  ⟨QuotientGroup.mk (normalizedDerivUnit W), by
    refine ⟨?_, ?_⟩
    · exact normalizedDeriv_mem_normSquared W
    · change (QuotientGroup.mk (normalizedDerivUnit W) : Units.modPow W.A 2) ∈
        W.selmerGroupA (𝓞 ℚ) S
      rw [W.mem_selmerGroupA_iff]
      intro p
      have hp : p = factor W Elkies28.E28Norm.e28Normal_f_irreducible :=
        Subtype.ext (Polynomial.Factors.coe_eq Elkies28.E28Norm.e28Normal_f_irreducible
          W.monic_f p)
      subst p
      rw [AdjoinRoot.modPowEquivPiFactors_mk]
      have hmap : Units.map
          (AdjoinRoot.projFactor W.f_ne_zero W.squarefree_f
            (factor W Elkies28.E28Norm.e28Normal_f_irreducible)).toMonoidHom
          (normalizedDerivUnit W) = normalizedDerivUnit W := by
        apply Units.ext
        exact projFactor_normalizedDeriv W
      rw [hmap]
      change (QuotientGroup.mk (normalizedDerivUnit W) : Units.modPow (AdjoinRoot W.f) 2) ∈
        W.selmerGroupFactor (𝓞 ℚ) S (factor W Elkies28.E28Norm.e28Normal_f_irreducible)
      exact normalizedDeriv_closed W
        (fun _ hv => W.isIntegralAt_of_notMem_badPrimes (𝓞 ℚ) hv)
        (fun _ hv => W.valuation_discr_eq_one_of_notMem_badPrimes (𝓞 ℚ) hv)⟩

end Elkies28.RealDescent
