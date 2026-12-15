import K28BDFPrimePower
import RouteE.QuadraticDiscriminant

/-!
# The assembled quadratic obstruction for Route E

At every finite cutoff, nongeneration modulo squares produces one record containing
the selected quadratic class character, its unramified totally real quadratic fixed
field, the associated nonprincipal ray character, and the analytic and prime-power
identities already certified by the BDF and class-field dictionaries.
-/

open scoped NumberField
open IsDedekindDomain
open New

namespace Elkies28.RouteE

noncomputable section

local instance quadraticObstructionAlgebraKΩ : Algebra K28Cubic.K New.Ω :=
  (New.Ω.fieldEmb K28Cubic.K).toAlgebra

/-- All finite, geometric, analytic, and prime-power consequences of a quadratic
obstruction to generation by prime ideal classes of norm below `T`. -/
structure QuadraticObstruction (T : ℕ) where
  κ : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ
  sq : κ ^ (2 : ℕ) = 1
  ne_one : κ ≠ 1
  m : Ideal (𝓞 K28Cubic.K)
  m_ne_bot : m ≠ ⊥
  χ : DedekindZetaZeroFree.RayClassCharacter K28Cubic.K m
  m_eq_top : m = ⊤
  nonprincipal : ¬χ.IsPrincipal
  finrank_eq_two : Module.finrank K28Cubic.K (K28Backward.classQuadraticH κ) = 2
  isTotallyReal : NumberField.IsTotallyReal (K28Backward.classQuadraticH κ)
  unramified : ∀ w : New.FinPlace (K28Backward.classQuadraticH κ),
    w.asIdeal.ramificationIdx (𝓞 K28Cubic.K) = 1
  discr_eq_sq : (NumberField.discr (K28Backward.classQuadraticH κ)).natAbs =
    (NumberField.discr K28Cubic.K).natAbs ^ 2
  small_primes : ∀ v : New.FinPlace K28Cubic.K,
    v.asIdeal.absNorm < T → χ v.asIdeal = 1
  prime_eq_class : ∀ v : New.FinPlace K28Cubic.K,
    χ v.asIdeal = (New.qzToComplex (κ v.classGroupMk) : ℂ)
  L_eq_artin : New.entireRayHeckeL K28Cubic.K χ =
    New.QZChar.artinHeckeL (K28Backward.galoisQZOfClassCharacter κ)
  P_eq_mul_L : ∀ s : ℂ,
    ElkiesAnalyticInterface.P (K28Backward.classQuadraticH κ) s =
      ElkiesAnalyticInterface.P K28Cubic.K s * New.entireRayHeckeL K28Cubic.K χ s
  zeroFree : ∀ {s : ℂ}, 31 / 32 < s.re → New.entireRayHeckeL K28Cubic.K χ s ≠ 0
  vonMangoldt_eq : ∀ n : ℕ, n < T →
    New.vonMangoldtRay K28Cubic.K χ n = (New.vonMangoldtK K28Cubic.K n : ℂ)
  primePowerSum_eq : BDFExact.bdfRayPrimePowerSum K28Cubic.K χ T =
    (BDFExact.bdfPrimePowerSum K28Cubic.K T : ℂ)

/-- Either the prime classes below `T` generate the class group modulo squares,
or all quadratic-obstruction data above are realized simultaneously. -/
theorem k28_twoSpan_or_quadraticObstruction (T : ℕ) :
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
        (Additive.ofMul '' BDFExact.smallPrimeClasses K28Cubic.K T) = ⊤ ∨
      Nonempty (QuadraticObstruction T) := by
  rcases BDFExact.k28_twoSpan_or_quadraticClassCharacter T with h | h
  · exact Or.inl h
  · obtain ⟨κ, hκ2, hκ, hκsmall⟩ := h
    obtain ⟨m, hm, χ, hmtop, hχnon, hprime, hL, hzero⟩ :=
      K28Backward.k28_ray_class_nonvanishing_of_re_gt hκ2 hκ
    have hfactor :=
      K28Backward.k28_classQuadraticH_poleRemovedZeta_factorization hκ2 hκ
    have hsmall : ∀ v : New.FinPlace K28Cubic.K,
        v.asIdeal.absNorm < T → χ v.asIdeal = 1 := by
      intro v hv
      rw [hprime v, hκsmall v hv]
      simp
    refine Or.inr ⟨{
      κ := κ
      sq := hκ2
      ne_one := hκ
      m := m
      m_ne_bot := hm
      χ := χ
      m_eq_top := hmtop
      nonprincipal := hχnon
      finrank_eq_two := K28Backward.finrank_classQuadraticH hκ2 hκ
      isTotallyReal := K28Backward.k28_isTotallyReal_classQuadraticH κ
      unramified := K28Backward.classQuadraticH_ramificationIdx_eq_one κ
      discr_eq_sq := K28Backward.natAbs_discr_classQuadraticH hκ2 hκ
      small_primes := hsmall
      prime_eq_class := hprime
      L_eq_artin := hL
      P_eq_mul_L := by
        intro s
        rw [hL]
        exact hfactor s
      zeroFree := hzero
      vonMangoldt_eq := fun n hn ↦ BDFExact.k28_vonMangoldtRay_eq_of_small T χ hsmall hn
      primePowerSum_eq := BDFExact.k28_bdfRayPrimePowerSum_eq_of_small T χ hsmall
    }⟩

/-- Every finite-prime value of the selected quadratic character is real. -/
theorem QuadraticObstruction.real_chi {T : ℕ} (O : QuadraticObstruction T)
    (v : New.FinPlace K28Cubic.K) : (O.χ v.asIdeal).im = 0 := by
  rw [O.prime_eq_class v]
  have hsquare : (O.κ v.classGroupMk) ^ (2 : ℕ) = 1 := by
    calc
      (O.κ v.classGroupMk) ^ (2 : ℕ) = (O.κ ^ (2 : ℕ)) v.classGroupMk := by
        rw [MonoidHom.pow_apply]
      _ = (1 : ClassGroup (𝓞 K28Cubic.K) →* Multiplicative New.QZ) v.classGroupMk := by
        rw [O.sq]
      _ = 1 := rfl
  have hunits : New.qzToComplex (O.κ v.classGroupMk) ^ (2 : ℕ) = 1 := by
    rw [← map_pow, hsquare, map_one]
  have hcomplex : (New.qzToComplex (O.κ v.classGroupMk) : ℂ) ^ (2 : ℕ) = 1 := by
    simpa using congrArg Units.val hunits
  rcases sq_eq_one_iff.mp hcomplex with h | h <;> rw [h] <;> simp

#print sig k28_twoSpan_or_quadraticObstruction
#print axioms k28_twoSpan_or_quadraticObstruction
assert_axioms_only k28_twoSpan_or_quadraticObstruction
assert_axioms_only QuadraticObstruction.real_chi

end
end Elkies28.RouteE
