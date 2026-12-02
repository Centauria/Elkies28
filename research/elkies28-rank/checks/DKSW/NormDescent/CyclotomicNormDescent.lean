import ClassicalCyclotomicEndpoint
import Lib.ClassField.Local.ArtinMap
import Lib.Tate.SemilocalAlgebras.NormTrace

/-!
# Relative norms of the constructed cyclotomic unit

The first part proves the normalized finite-place valuation formula for a
relative algebra norm.  It uses only the pinned semilocal norm factorization
and the pinned local-norm valuation theorem.  No norm formula is postulated.
-/

noncomputable section

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal Function Pointwise QuotientGroup

open scoped Classical BigOperators GroundTheory.Global.SemiLocal

namespace NormDescent

open IsDedekindDomain Valued GroundTheory.Global

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- The two pinned extensions of `K → L` to completions agree. -/
theorem locMap_eq_completionMap (v : FinPlace K) (w : FinPlace L)
    [w.asIdeal.LiesOver v.asIdeal] (h : w.below K = v) :
    locMap (algebraMap K L) h = SemiLocal.completionMap v w := by
  apply RingHom.ext
  intro x
  exact (HeightOneSpectrum.denseRange_algebraMap K v).eq
    (f := locMap (algebraMap K L) h) (g := SemiLocal.completionMap v w)
    (fun a ↦ by
      rw [locMap_algebraMap, SemiLocal.completionMap_algebraMap,
        IsScalarTower.algebraMap_apply K L (w.adicCompletion L)])
    (continuous_locMap (algebraMap K L) h)
    (SemiLocal.continuous_completionMap v w) x

/-- The `locMap` and semilocal completion-map algebra structures coincide. -/
theorem algebra_locMap_eq_completionMap (v : FinPlace K) (w : FinPlace L)
    [w.asIdeal.LiesOver v.asIdeal] (h : w.below K = v) :
    (locMap (algebraMap K L) h).toAlgebra =
      (SemiLocal.completionMap v w).toAlgebra := by
  apply Algebra.algebra_ext
  intro x
  exact DFunLike.congr_fun (locMap_eq_completionMap v w h) x

/-- Valuation of a completion algebra norm, with the inertia degree as the
exponent.  Ramification is already encoded in the two normalized valuations. -/
theorem valuation_algebraNorm_completionMap (v : FinPlace K) (w : FinPlace L)
    [w.asIdeal.LiesOver v.asIdeal] (h : w.below K = v) (x : L) (hx : x ≠ 0) :
    letI : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
      (SemiLocal.completionMap v w).toAlgebra
    Valued.v (Algebra.norm (v.adicCompletion K)
      (algebraMap L (w.adicCompletion L) x)) =
        (w.valuation L x) ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  subst v
  letI algC : Algebra ((w.below K).adicCompletion K) (w.adicCompletion L) :=
    (SemiLocal.completionMap (w.below K) w).toAlgebra
  letI algL : Algebra ((w.below K).adicCompletion K) (w.adicCompletion L) :=
    (locMap (algebraMap K L) rfl).toAlgebra
  letI : Module.Finite ((w.below K).adicCompletion K) (w.adicCompletion L) :=
    (New.IsPlaceOver.finite_and_localNorm_eq_norm K w).1
  have hx' : algebraMap L (w.adicCompletion L) x ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap L (w.adicCompletion L)).injective).2 hx
  let y : (w.adicCompletion L)ˣ := Units.mk0 _ hx'
  have hv := New.v_localNorm (K := K)
    (Ideal.absNorm_pow_inertiaDeg (w.below K).asIdeal w.asIdeal) y
  have hn := (New.IsPlaceOver.finite_and_localNorm_eq_norm K w).2 y
  rw [hn] at hv
  have hv' : Valued.v (Algebra.norm ((w.below K).adicCompletion K)
      (algebraMap L (w.adicCompletion L) x)) =
        (w.valuation L x) ^ w.asIdeal.inertiaDeg (𝓞 K) := by
    simpa only [Units.coe_map, MonoidHom.coe_coe, y, Units.val_mk0,
      New.v_algebraMap_eq_valuation] using hv
  have ha : algL = algC := algebra_locMap_eq_completionMap (w.below K) w rfl
  rw [ha] at hv'
  exact hv'

/-- **Normalized relative-norm valuation formula.**  The fibre over `v`
contributes the product of the valuations at its places, raised to their
inertia degrees.  No split or unramified hypothesis is needed. -/
theorem valuation_norm_eq_prod_pow_inertiaDeg (v : FinPlace K) (x : L) (hx : x ≠ 0) :
    v.valuation K (Algebra.norm K x) =
      ∏ w : SemiLocal.PlacesOver L v,
        (w.1.valuation L x) ^ w.1.asIdeal.inertiaDeg (𝓞 K) := by
  have hprod := congrArg Valued.v
    (SemiLocal.algebraMap_norm_eq_prod (K := K) (L := L) v x)
  rw [New.v_algebraMap_eq_valuation, map_prod] at hprod
  rw [hprod]
  apply Finset.prod_congr rfl
  intro w _
  let hbelow : FinPlace.below K w.1 = v := HeightOneSpectrum.ext w.2.over.symm
  have hw := valuation_algebraNorm_completionMap v w.1 hbelow x hx
  exact hw

/-- Restriction of finite places is transitive in a tower of number fields. -/
theorem below_below_of_tower {K M L : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field L] [NumberField L]
    [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
    (w : FinPlace L) : (w.below M).below K = w.below K := by
  apply HeightOneSpectrum.ext
  change Ideal.comap (algebraMap (𝓞 K) (𝓞 M))
    (Ideal.comap (algebraMap (𝓞 M) (𝓞 L)) w.asIdeal) =
      Ideal.comap (algebraMap (𝓞 K) (𝓞 L)) w.asIdeal
  rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]

/-- If every complex embedding of `x` has norm one, every complex embedding
of every relative algebra norm of `x` also has norm one. -/
theorem complexNorm_algebraNorm_eq_one (x : L)
    (hx : ∀ ψ : L →+* ℂ, ‖ψ x‖ = 1) (φ : K →+* ℂ) :
    ‖φ (Algebra.norm K x)‖ = 1 := by
  letI : Algebra K ℂ := φ.toAlgebra
  let j : L →ₐ[K] ℂ := IsAlgClosed.lift
  letI : Algebra L ℂ := j.toRingHom.toAlgebra
  letI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq (fun r ↦ (j.commutes r).symm)
  have hprod := Algebra.norm_eq_prod_embeddings K ℂ x
  change φ (Algebra.norm K x) = ∏ σ : L →ₐ[K] ℂ, σ x at hprod
  calc
    ‖φ (Algebra.norm K x)‖ = ‖∏ σ : L →ₐ[K] ℂ, σ x‖ := congrArg norm hprod
    _ = ∏ σ : L →ₐ[K] ℂ, ‖σ x‖ := norm_prod _ _
    _ = 1 := by
      apply Finset.prod_eq_one
      intro σ _
      exact hx σ.toRingHom

/-- Logarithm of a finite product of nonzero elements of `ℤᵐ⁰`. -/
private lemma log_prod_of_ne_zero {ι : Type} (s : Finset ι) (f : ι → WithZero (Multiplicative ℤ))
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).log = ∑ i ∈ s, (f i).log := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        WithZero.log_mul (hf a (Finset.mem_insert_self a s))
          (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Additive normalized orders of a relative norm, with the inertia-degree
weights visible.  This is the form used in character/orbit readings. -/
theorem neg_log_valuation_norm_eq_sum_inertiaDeg (v : FinPlace K) (x : L) (hx : x ≠ 0) :
    -(v.valuation K (Algebra.norm K x)).log =
      ∑ w : SemiLocal.PlacesOver L v,
        w.1.asIdeal.inertiaDeg (𝓞 K) • (-(w.1.valuation L x).log) := by
  have hlog := congrArg WithZero.log (valuation_norm_eq_prod_pow_inertiaDeg v x hx)
  rw [log_prod_of_ne_zero Finset.univ
    (fun w : SemiLocal.PlacesOver L v ↦
      (w.1.valuation L x) ^ w.1.asIdeal.inertiaDeg (𝓞 K))
    (fun w _ ↦ pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx))] at hlog
  simp_rw [WithZero.log_pow] at hlog
  calc
    -(v.valuation K (Algebra.norm K x)).log =
        -(∑ w : SemiLocal.PlacesOver L v,
          w.1.asIdeal.inertiaDeg (𝓞 K) • (w.1.valuation L x).log) := by rw [hlog]
    _ = ∑ w : SemiLocal.PlacesOver L v,
        w.1.asIdeal.inertiaDeg (𝓞 K) • (-(w.1.valuation L x).log) := by
      rw [← sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [smul_neg]

end NormDescent

/-- The actual smoothed Jacobi unit descends by relative norm to every CM
intermediate field of `rationalCyclotomicField M`.  Its normalized order at
every finite place of the CM subfield is the explicit inertia-weighted fibre
sum over places of the original cyclotomic field.  Away from the selected
rational prime `p`, the descended unit still has valuation one. -/
theorem exists_cyclotomic_smoothed_unit_norm_descent
    {M c q : ℕ} [NeZero M] [NeZero q] {p : ℕ} [hp : Fact p.Prime]
    {B : ClosurePlace}
    (hM1 : M ≠ 1) (hq : q.Prime)
    (hB : IsPlaceOver B (ratPlace hp.out))
    (hpqM : p ≡ 1 [MOD q * M]) (hcq : c.Coprime q)
    (hqM : q.Coprime M) (hc : c.Coprime M) :
    ∃ u : (rationalCyclotomicField M)ˣ,
      ∀ (k : IntermediateField ℚ (rationalCyclotomicField M)) [IsCMField k],
        (∀ φ : k →+* ℂ, ‖φ ((Units.map (Algebra.norm k) u : kˣ) : k)‖ = 1) ∧
        (∀ v : FinPlace k,
          -(v.valuation k ((Units.map (Algebra.norm k) u : kˣ) : k)).log =
            ∑ w : GroundTheory.Global.SemiLocal.PlacesOver (rationalCyclotomicField M) v,
              w.1.asIdeal.inertiaDeg (𝓞 k) •
                (-((w.1.valuation (rationalCyclotomicField M)
                  (u : rationalCyclotomicField M)).log))) ∧
        (∀ v : FinPlace k, v.below ℚ ≠ ratPlace hp.out →
          v.valuation k ((Units.map (Algebra.norm k) u : kˣ) : k) = 1) := by
  obtain ⟨u, huarch, huoff, _, _⟩ := exists_cyclotomic_smoothed_unit_orbit_endpoint
    hM1 hq hB hpqM hcq hqM hc
  refine ⟨u, ?_⟩
  intro k _
  refine ⟨?_, ?_, ?_⟩
  · intro φ
    simpa only [Units.coe_map] using
      NormDescent.complexNorm_algebraNorm_eq_one (u : rationalCyclotomicField M) huarch φ
  · intro v
    simpa only [Units.coe_map, MonoidHom.coe_coe] using
      NormDescent.neg_log_valuation_norm_eq_sum_inertiaDeg v
        (u : rationalCyclotomicField M) u.ne_zero
  · intro v hv
    have hwval (w : GroundTheory.Global.SemiLocal.PlacesOver
        (rationalCyclotomicField M) v) :
        w.1.valuation (rationalCyclotomicField M)
          (u : rationalCyclotomicField M) = 1 := by
      apply huoff w.1
      intro hw
      apply hv
      have hbelow : FinPlace.below k w.1 = v :=
        IsDedekindDomain.HeightOneSpectrum.ext w.2.over.symm
      calc
        v.below ℚ = (FinPlace.below k w.1).below ℚ := by rw [hbelow]
        _ = FinPlace.below ℚ w.1 := NormDescent.below_below_of_tower w.1
        _ = ratPlace hp.out := hw
    simp only [Units.coe_map, MonoidHom.coe_coe]
    rw [NormDescent.valuation_norm_eq_prod_pow_inertiaDeg v
      (u : rationalCyclotomicField M) u.ne_zero]
    simp only [hwval, one_pow, Finset.prod_const_one]

/-- The character factor at `c` is a nonzero complex unit under the retained
coprimality hypothesis. -/
lemma cyclotomicDirichletCharacter_natCast_ne_zero {M c : ℕ} [NeZero M]
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (hc : c.Coprime M) :
    cyclotomicDirichletCharacter ψ (c : ZMod M) ≠ 0 := by
  let a : (ZMod M)ˣ := ZMod.unitOfCoprime c hc
  have heval : cyclotomicDirichletCharacter ψ (c : ZMod M) =
      (qzToComplex (ψ a) : ℂ) := by
    simpa only [a, ZMod.coe_unitOfCoprime] using
      cyclotomicDirichletCharacter_apply_unit ψ a
  rw [heval]
  exact Units.ne_zero _

/-- Exact vanishing criterion for the surviving Jacobi smoothing difference.
In particular, division by this factor is legitimate exactly when `c ≠ 1`. -/
lemma cyclotomic_smoothing_sub_ne_zero_iff {M c : ℕ} [NeZero M]
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (hc : c.Coprime M) :
    (c : ℂ) - (cyclotomicDirichletCharacter ψ (c : ZMod M))⁻¹ ≠ 0 ↔ c ≠ 1 := by
  let a : (ZMod M)ˣ := ZMod.unitOfCoprime c hc
  have heval : cyclotomicDirichletCharacter ψ (c : ZMod M) =
      (qzToComplex (ψ a) : ℂ) := by
    simpa only [a, ZMod.coe_unitOfCoprime] using
      cyclotomicDirichletCharacter_apply_unit ψ a
  constructor
  · intro h hc1
    subst c
    simp at h
  · intro hc1 hzero
    have heq : (c : ℂ) = (cyclotomicDirichletCharacter ψ (c : ZMod M))⁻¹ :=
      sub_eq_zero.mp hzero
    have hnorm := congrArg norm heq
    rw [Complex.norm_natCast, norm_inv, heval, norm_qzToComplex, inv_one] at hnorm
    have : c = 1 := by exact_mod_cast hnorm
    exact hc1 this

/-- The full retained analytic prefix is nonzero exactly in the nontrivial
smoothing case `c ≠ 1`; the inverse character at `q` causes no extra zero. -/
lemma cyclotomic_smoothing_prefix_ne_zero_iff {M c q : ℕ} [NeZero M]
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (hqM : q.Coprime M) (hc : c.Coprime M) :
    2 * (cyclotomicDirichletCharacter ψ (q : ZMod M))⁻¹ *
        ((c : ℂ) - (cyclotomicDirichletCharacter ψ (c : ZMod M))⁻¹) ≠ 0 ↔ c ≠ 1 := by
  have hq0 := cyclotomicDirichletCharacter_natCast_ne_zero ψ hqM
  have hciff := cyclotomic_smoothing_sub_ne_zero_iff ψ hc
  constructor
  · intro h
    exact hciff.mp (fun hzero ↦ h (by rw [hzero, mul_zero]))
  · intro hc1
    exact mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hq0)) (hciff.mpr hc1)

end New.OddPart

#print axioms New.OddPart.NormDescent.locMap_eq_completionMap
#print axioms New.OddPart.NormDescent.algebra_locMap_eq_completionMap
#print axioms New.OddPart.NormDescent.valuation_algebraNorm_completionMap
#print axioms New.OddPart.NormDescent.valuation_norm_eq_prod_pow_inertiaDeg

#print axioms New.OddPart.NormDescent.neg_log_valuation_norm_eq_sum_inertiaDeg
#print axioms New.OddPart.exists_cyclotomic_smoothed_unit_norm_descent
#print axioms New.OddPart.cyclotomicDirichletCharacter_natCast_ne_zero
#print axioms New.OddPart.cyclotomic_smoothing_sub_ne_zero_iff
#print axioms New.OddPart.cyclotomic_smoothing_prefix_ne_zero_iff

#print axioms New.OddPart.NormDescent.complexNorm_algebraNorm_eq_one
#print axioms New.OddPart.NormDescent.below_below_of_tower
