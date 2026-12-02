import CyclotomicNormDescent
import Lib.Tate.SemilocalAlgebras.Galois

/-!
# Smoothing congruences after a relative norm

For a finite Galois extension `L/K`, the norm is the product of the Galois
conjugates.  Principal-unit congruences at every place above `v` therefore
persist after the norm.  The argument is a product calculation at a place,
not the false substitution `N (u - 1) = N u - 1`.
-/

noncomputable section

namespace New.OddPart.NormDescent

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal Function Pointwise QuotientGroup

open scoped Classical BigOperators GroundTheory.Global.SemiLocal

open IsDedekindDomain GroundTheory.Global

/-- A finite product of principal units at a valuation is a principal unit. -/
theorem valuation_prod_sub_one_lt_one
    {ι R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation R Γ) (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, ν (f i - 1) < 1) :
    ν (∏ i ∈ s, f i - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' : ν (f a - 1) < 1 := hf a (Finset.mem_insert_self a s)
    have hs' : ν (∏ i ∈ s, f i - 1) < 1 :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hval : ν (∏ i ∈ s, f i) = 1 := by
      calc
        ν (∏ i ∈ s, f i) = ν (1 + ((∏ i ∈ s, f i) - 1)) := by congr 1; ring
        _ = 1 := ν.map_one_add_of_lt hs'
    calc
      ν (f a * (∏ i ∈ s, f i) - 1) =
          ν ((f a - 1) * (∏ i ∈ s, f i) + ((∏ i ∈ s, f i) - 1)) := by
            congr 1
            ring
      _ ≤ max (ν ((f a - 1) * (∏ i ∈ s, f i)))
          (ν ((∏ i ∈ s, f i) - 1)) := ν.map_add _ _
      _ < 1 := by
        rw [map_mul, hval, mul_one]
        exact max_lt ha' hs'

/-- At a place of `L`, all Galois conjugates of `u` are principal units if the
transformed-place hypotheses hold.  Consequently the image of the norm is a
principal unit there. -/
theorem valuation_algebraMap_norm_sub_one_lt_one
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (w : FinPlace L) (u : L)
    (hu : ∀ σ : Gal(L/K), (σ⁻¹ • w).valuation L (u - 1) < 1) :
    w.valuation L (algebraMap K L (Algebra.norm K u) - 1) < 1 := by
  have hnorm : algebraMap K L (Algebra.norm K u) = ∏ σ : Gal(L/K), σ u :=
    Algebra.norm_eq_prod_automorphisms K u
  rw [hnorm]
  refine valuation_prod_sub_one_lt_one _ Finset.univ (fun σ : Gal(L/K) ↦ σ u) ?_
  intro σ hσ
  have heq : σ⁻¹ (σ u - 1) = u - 1 := by
    rw [map_sub, map_one, ← AlgEquiv.mul_apply]
    simp
  rw [← SemiLocal.valuation_smul σ⁻¹ w (σ u - 1), heq]
  exact hu σ

/-- The fibre of finite places over a finite place is nonempty. -/
theorem nonempty_placesOver
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (v : FinPlace K) :
    Nonempty (SemiLocal.PlacesOver (L := L) v) := by
  letI : Nonempty (v.asIdeal.primesOver (𝓞 L)) := Ideal.nonempty_primesOver v.asIdeal
  exact (SemiLocal.placesOverEquiv (L := L) v).nonempty

/-- Principal-unit congruences descend through a relative norm, with no
unramified or complete-splitting hypothesis. -/
theorem valuation_norm_sub_one_lt_one
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (v : FinPlace K) (u : L)
    (hu : ∀ w : FinPlace L, w.below K = v → w.valuation L (u - 1) < 1) :
    v.valuation K (Algebra.norm K u - 1) < 1 := by
  let w : SemiLocal.PlacesOver (L := L) v := Classical.choice (nonempty_placesOver v)
  have he : w.1.asIdeal.ramificationIdx (𝓞 K) ≠ 0 :=
    (w.1.asIdeal.ramificationIdx_pos (𝓞 K)).ne'
  rw [← pow_lt_one_iff he, v.valuation_liesOver L w.1, map_sub, map_one]
  apply valuation_algebraMap_norm_sub_one_lt_one w.1 u
  intro σ
  apply hu (σ⁻¹ • w).1
  exact IsDedekindDomain.HeightOneSpectrum.ext (σ⁻¹ • w).2.over.symm

end New.OddPart.NormDescent

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal Function Pointwise QuotientGroup

open scoped Classical BigOperators GroundTheory.Global.SemiLocal

open IsDedekindDomain GroundTheory.Global

/-- The actual cyclotomic smoothed unit and all its old norm-descent clauses,
now together with the literal smoothing congruence after norm descent. -/
theorem exists_cyclotomic_smoothed_unit_norm_descent_with_congruence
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
          v.valuation k ((Units.map (Algebra.norm k) u : kˣ) : k) = 1) ∧
        (∀ v : FinPlace k, v.below ℚ = ratPlace hq →
          v.valuation k (((Units.map (Algebra.norm k) u : kˣ) : k) - 1) < 1) := by
  obtain ⟨u, huarch, huoff, _, huq⟩ := exists_cyclotomic_smoothed_unit_orbit_endpoint
    hM1 hq hB hpqM hcq hqM hc
  refine ⟨u, ?_⟩
  intro k _
  letI : IsGalois k (rationalCyclotomicField M) :=
    IsGalois.tower_top_of_isGalois ℚ k (rationalCyclotomicField M)
  refine ⟨?_, ?_, ?_, ?_⟩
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
  · intro v hv
    simp only [Units.coe_map, MonoidHom.coe_coe]
    apply NormDescent.valuation_norm_sub_one_lt_one v (u : rationalCyclotomicField M)
    intro w hw
    apply huq w
    calc
      w.below ℚ = (w.below k).below ℚ := (NormDescent.below_below_of_tower w).symm
      _ = v.below ℚ := by rw [hw]
      _ = ratPlace hq := hv

end New.OddPart

#print axioms New.OddPart.NormDescent.valuation_prod_sub_one_lt_one
#print axioms New.OddPart.NormDescent.valuation_algebraMap_norm_sub_one_lt_one
#print axioms New.OddPart.NormDescent.nonempty_placesOver
#print axioms New.OddPart.NormDescent.valuation_norm_sub_one_lt_one
#print axioms New.OddPart.exists_cyclotomic_smoothed_unit_norm_descent_with_congruence
