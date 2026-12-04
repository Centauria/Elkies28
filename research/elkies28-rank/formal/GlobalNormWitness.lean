import LocalNormRankOne
import FactorRingTransport

open Polynomial WeierstrassCurve IsDedekindDomain

namespace Elkies28.DerivativeWitness

noncomputable section

variable {K R : Type*} [Field K] [CharZero K]
  [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]
  (W : Affine K) [W.IsElliptic] [W.IsCharNeTwoNF]
  [hf : Fact (Irreducible W.f)]

local instance preferredSeparable : Algebra.IsSeparable K
    (AdjoinRoot ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X])) :=
  AdjoinRoot.isSeparable_of_separable W.separable_f
    (Elkies28.NormalFactor.factor W hf.out)

local instance preferredDedekind : IsDedekindDomain
    (W.ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out)) :=
  W.isDedekindDomain_ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out)

variable [IsFractionRing (W.ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out))
  (AdjoinRoot W.f)]

variable [IsFractionRing (W.ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out))
  (AdjoinRoot ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X]))]

local instance preferredNormModule (S : Set (HeightOneSpectrum R)) : Module (ZMod 2)
    (Additive (Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
      (Elkies28.NormalFactor.factor W hf.out))) :=
  Elkies28.NormalFactor.factorNormRestrictedZMod2Module W S
    (Elkies28.NormalFactor.factor W hf.out)

/-- The derivative of the pinned two-division polynomial at its root. -/
noncomputable def derivRoot : AdjoinRoot W.f :=
  3 * AdjoinRoot.root W.f ^ 2 +
    2 * algebraMap K (AdjoinRoot W.f) W.a₂ * AdjoinRoot.root W.f +
      algebraMap K (AdjoinRoot W.f) W.a₄

lemma norm_derivRoot : Algebra.norm K (derivRoot W) = -W.f.discr := by
  letI : Module.Finite K (AdjoinRoot W.f) := (AdjoinRoot.powerBasis W.f_ne_zero).finite
  letI : Algebra.IsSeparable K (AdjoinRoot W.f) :=
    AdjoinRoot.isSeparable_of_separable W.separable_f
      (Elkies28.NormalFactor.factor W hf.out)
  have hd := AdjoinRoot.discr_powerBasis_eq_discr W.monic_f
    (show W.f.derivative.natDegree = W.f.natDegree - 1 by
      rw [W.natDegree_f, W.natDegree_derivative_f (by norm_num : (3 : K) ≠ 0)])
  have hn := Algebra.discr_powerBasis_eq_norm K (AdjoinRoot.powerBasis W.f_ne_zero)
  have hmin : minpoly K (AdjoinRoot.root W.f) = W.f :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic W.monic_f
  have hderiv : (aeval (AdjoinRoot.root W.f)) W.f.derivative = derivRoot W := by
    rw [W.derivative_f]
    simp only [Polynomial.aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C,
      eval₂_X, AdjoinRoot.algebraMap_eq, derivRoot]
    have h3 : (AdjoinRoot.of W.f) (3 : K) = (3 : AdjoinRoot W.f) := by
      exact map_natCast (AdjoinRoot.of W.f) 3
    have h2 : (AdjoinRoot.of W.f) (2 : K) = (2 : AdjoinRoot W.f) := by
      exact map_natCast (AdjoinRoot.of W.f) 2
    rw [h3, map_mul, h2]
  have hfin : Module.finrank K (AdjoinRoot W.f) = 3 := by
    rw [PowerBasis.finrank, AdjoinRoot.powerBasis_dim W.f_ne_zero, W.natDegree_f]
  have hh : ((-1 : K) ^ 3) * Algebra.norm K (derivRoot W) = W.f.discr := by
    have hn' := hn.symm.trans hd
    simpa only [hfin, show (3 * (3 - 1) / 2) = 3 by norm_num,
      AdjoinRoot.powerBasis_gen, hmin, hderiv] using hn'
  linear_combination -hh

lemma derivRoot_ne_zero : derivRoot W ≠ 0 := by
  letI : Module.Finite K (AdjoinRoot W.f) := (AdjoinRoot.powerBasis W.f_ne_zero).finite
  intro hzero
  have hnorm := norm_derivRoot W
  rw [hzero, Algebra.norm_zero] at hnorm
  exact W.discr_f_ne_zero (neg_eq_zero.mp hnorm.symm)

lemma norm_disc_ne_zero : Algebra.norm K (derivRoot W) ≠ 0 := by
  rw [norm_derivRoot W]
  exact neg_ne_zero.mpr W.discr_f_ne_zero

/-- Dividing by the base norm normalizes the norm to a square. -/
noncomputable def normalizedDeriv : AdjoinRoot W.f :=
  derivRoot W / algebraMap K (AdjoinRoot W.f) (Algebra.norm K (derivRoot W))

lemma normalizedDeriv_ne_zero : normalizedDeriv W ≠ 0 := by
  rw [normalizedDeriv]
  apply div_ne_zero (derivRoot_ne_zero W)
  intro hc
  apply norm_disc_ne_zero W
  apply (algebraMap K (AdjoinRoot W.f)).injective
  simpa using hc

/-- The normalized derivative as a unit of the actual factor field. -/
noncomputable def normalizedDerivUnit : (AdjoinRoot W.f)ˣ :=
  Units.mk0 (normalizedDeriv W) (normalizedDeriv_ne_zero W)

lemma norm_normalizedDeriv :
    Algebra.norm K (normalizedDeriv W) = (Algebra.norm K (derivRoot W))⁻¹ ^ 2 := by
  letI : Module.Finite K (AdjoinRoot W.f) := (AdjoinRoot.powerBasis W.f_ne_zero).finite
  have hden : algebraMap K (AdjoinRoot W.f) (Algebra.norm K (derivRoot W)) ≠ 0 := by
    intro hc
    apply norm_disc_ne_zero W
    apply (algebraMap K (AdjoinRoot W.f)).injective
    simpa using hc
  have hmul : normalizedDeriv W *
      algebraMap K (AdjoinRoot W.f) (Algebra.norm K (derivRoot W)) = derivRoot W := by
    rw [normalizedDeriv, div_mul_cancel₀ _ hden]
  have h := congrArg (Algebra.norm K) hmul
  have hfin : Module.finrank K (AdjoinRoot W.f) = 3 := by
    rw [AdjoinRoot.finrank_eq_natDegree W.f_ne_zero, W.natDegree_f]
  rw [map_mul, Algebra.norm_algebraMap, hfin] at h
  have hc := norm_disc_ne_zero W
  calc
    Algebra.norm K (normalizedDeriv W) =
        Algebra.norm K (derivRoot W) / Algebra.norm K (derivRoot W) ^ 3 :=
      (eq_div_iff (pow_ne_zero 3 hc)).2 h
    _ = (Algebra.norm K (derivRoot W))⁻¹ ^ 2 := by
      field_simp

lemma normalizedDeriv_mem_normSquared :
    (QuotientGroup.mk (normalizedDerivUnit W) : Units.modPow (AdjoinRoot W.f) 2) ∈
      Elkies28.NormalFactor.FactorNormSquaredSelmer W
        (Elkies28.NormalFactor.factor W hf.out) := by
  rw [Elkies28.NormalFactor.FactorNormSquaredSelmer, MonoidHom.mem_ker,
    Units.modPow.map_mk]
  apply Units.modPow.mk_eq_one_iff_isSquare.mpr
  change IsSquare (Algebra.norm K (normalizedDeriv W))
  refine ⟨(Algebra.norm K (derivRoot W))⁻¹, ?_⟩
  rw [norm_normalizedDeriv W]
  ring

lemma normalizedDeriv_closed {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K))
    (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1) :
    (QuotientGroup.mk (normalizedDerivUnit W) : Units.modPow (AdjoinRoot W.f) 2) ∈
      W.selmerGroupFactor R S (Elkies28.NormalFactor.factor W hf.out) := by
  rw [W.mem_selmerGroupFactor_unit_iff R S (Elkies28.NormalFactor.factor W hf.out)]
  intro w hw
  have hv := W.under_notMem_of_notMem_primesAbove R
    (Elkies28.NormalFactor.factor W hf.out) hw
  apply w.dvd_toAdd_valuationOfNeZero (n := 2) (z := 1)
  change w.valuation (AdjoinRoot
    ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X]))
      (normalizedDeriv W) = w.valuation _ 1 ^ 2
  have hd : w.valuation (AdjoinRoot
      ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X])) (derivRoot W) = 1 := by
    exact W.valuation_deriv_root_eq_one R
      (Elkies28.NormalFactor.factor W hf.out) (hS _ hv) (hSd _ hv)
  rw [normalizedDeriv, map_div₀, hd]
  have hc : w.valuation (AdjoinRoot
      ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X]))
      (algebraMap K (AdjoinRoot
        ((Elkies28.NormalFactor.factor W hf.out : W.f.Factors) : K[X]))
        (Algebra.norm K (derivRoot W))) = 1 := by
    rw [norm_derivRoot W, map_neg, Valuation.map_neg]
    rw [← W.valuation_algebraMap_eq R
      (Elkies28.NormalFactor.factor W hf.out) w W.f.discr, hSd _ hv, one_pow]
  rw [hc]
  simp

/-- The normalized derivative class in the actual norm-restricted preferred factor. -/
noncomputable def factorClass {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K))
    (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1) :
    Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
      (Elkies28.NormalFactor.factor W hf.out) :=
  ⟨QuotientGroup.mk (normalizedDerivUnit W),
    normalizedDeriv_mem_normSquared W, normalizedDeriv_closed W hS hSd⟩

/-- A single on-S valuation as an F2-linear functional on the factor group. -/
noncomputable def factorValuation {S : Set (HeightOneSpectrum R)}
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R
      (Elkies28.NormalFactor.factor W hf.out))) :
    letI : Module (ZMod 2)
      (Additive (Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
        (Elkies28.NormalFactor.factor W hf.out))) :=
      Elkies28.NormalFactor.factorNormRestrictedZMod2Module W S
        (Elkies28.NormalFactor.factor W hf.out)
    Additive (Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
      (Elkies28.NormalFactor.factor W hf.out)) →ₗ[ZMod 2] ZMod 2 :=
  letI : Module (ZMod 2)
    (Additive (Elkies28.NormalFactor.FactorNormRestrictedSelmer W S
      (Elkies28.NormalFactor.factor W hf.out))) :=
    Elkies28.NormalFactor.factorNormRestrictedZMod2Module W S
      (Elkies28.NormalFactor.factor W hf.out)
  AddMonoidHom.toZModLinearMap 2
  { toFun := fun x => (Multiplicative.toAdd
      (w.valuationOfNeZeroMod 2 ((Additive.toMul x).1) : Multiplicative (ZMod 2)) : ZMod 2)
    map_zero' := by simp
    map_add' := by
      intro x y
      change (Multiplicative.toAdd (w.valuationOfNeZeroMod 2
        (((Additive.toMul x).1 * (Additive.toMul y).1)) : Multiplicative (ZMod 2)) : ZMod 2) = _
      rw [map_mul]
      rfl }

/-- A simple normalized-derivative pole certifies that this actual factor
valuation functional is nonzero. -/
lemma factorValuation_ne_zero {S : Set (HeightOneSpectrum R)}
    (hS : ∀ v ∉ S, W.IsIntegralAt (v.valuation K))
    (hSd : ∀ v ∉ S, v.valuation K W.f.discr = 1)
    (w : HeightOneSpectrum (W.ringOfIntegersFactor R (Elkies28.NormalFactor.factor W hf.out)))
    (hw : w.valuationOfNeZero (normalizedDerivUnit W) = Multiplicative.ofAdd 1) :
    factorValuation W (S := S) w ≠ 0 := by
  intro hzero
  have h := LinearMap.congr_fun hzero (Additive.ofMul (factorClass W hS hSd))
  change (Multiplicative.toAdd
    (w.valuationOfNeZeroMod 2 (QuotientGroup.mk (normalizedDerivUnit W))
      : Multiplicative (ZMod 2)) : ZMod 2) = 0 at h
  rw [HeightOneSpectrum.valuationOfNeZeroMod_mk, hw] at h
  norm_num at h

#print axioms Elkies28.DerivativeWitness.norm_derivRoot
#print axioms Elkies28.DerivativeWitness.normalizedDeriv_ne_zero
#print axioms Elkies28.DerivativeWitness.normalizedDeriv_mem_normSquared
#print axioms Elkies28.DerivativeWitness.normalizedDeriv_closed
#print axioms Elkies28.DerivativeWitness.factorClass
#print axioms Elkies28.DerivativeWitness.factorValuation_ne_zero

end

end Elkies28.DerivativeWitness
