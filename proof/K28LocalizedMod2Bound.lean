import K28LocalizedMod2Characters
import K28LocalizedPrimeTransport
import LocalizedEvaluationBoundCore

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000

/-!
# Conditional dimension bounds through genuine small-localized characters

No instance of `ordinaryPi` surjectivity and no equality ranging over the whole
integral kernel is asserted here.  The three actual arithmetic/computational
inputs, when needed, are explicitly hypotheses:

* `hrows`: all retained FullData rows really define the zero class;
* `hgen`: the localized images of the 92638 prime classes span `V0`;
* a small-prime restriction matrix `C` on Nmod coefficients, with rank ≥ 5.

The kernel of evaluation Phi may be nonzero; it is retained as `δ`.
-/

open Polynomial NumberField IsDedekindDomain
namespace Elkies28.K28LocalizedMod2Bound

open Elkies28.FactorRingTransport
open Elkies28.LargeRamifiedFactorCover
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28TwoLocal
open Elkies28.K28LocalizedMod2Characters

noncomputable section

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩

local instance : IsDedekindDomain FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsFractionRing FactorIntegers FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

local instance : IsIntegralClosure FactorIntegers (𝓞 ℚ) FactorField :=
  integralClosure.isIntegralClosure _ _

local instance : Finite (ClassGroup (smallPlaces.integer FactorField)) := by
  letI : Finite (ClassGroup FactorIntegers) :=
    NumberField.finite_classGroup_integralClosure ℚ FactorField
  exact Finite.of_surjective (ClassGroup.extendedHom FactorIntegers _)
    (IsDedekindDomain.SInteger.extendedHom_surjective FactorField smallPlaces)

/-- A finite-dimensional `F₂`-dual is again a finite type. This derives the
`Finite` requirement of the generic linear-algebra core, not a hidden assumption. -/
local instance characterFinite : Finite Character :=
  Module.finite_of_finite (ZMod 2)

/-- Whether the formula is stated with generations or a spanning set, injectivity
of Phi needs the localized prime classes to span V0. -/
theorem characterEvaluation_injective_of_span
    (hgen : Submodule.span (ZMod 2) (Set.range localizedModTwo) = ⊤) :
    Function.Injective characterEvaluation := by
  intro χ ψ hχψ
  apply LinearMap.ext
  have heq : ∀ x ∈ Set.range localizedModTwo, χ x = ψ x := by
    rintro _ ⟨j, rfl⟩
    exact congrFun hχψ j
  have hle : (⊤ : Submodule (ZMod 2) ModTwoClassGroup) ≤
      { carrier := {x | χ x = ψ x}
        zero_mem' := by simp
        add_mem' := by simp_all
        smul_mem' := by simp_all } := by
    rw [← hgen]
    exact Submodule.span_le.mpr (fun _ hx => heq _ hx)
  intro x
  exact hle trivial

/-- Convenience form using Fintype's explicit span-of-range formulation. -/
theorem characterEvaluation_injective_of_twoSpan
    (hgen : ⊤ ≤ Submodule.span (ZMod 2) (Set.range localizedModTwo)) :
    Function.Injective characterEvaluation :=
  characterEvaluation_injective_of_span (top_unique hgen)

/-- Evaluation is genuinely injective once hgen is proved; it is not assumed
in the kernel/dimension statements below. -/
theorem characterEvaluation_ker_eq_bot_of_span
    (hgen : Submodule.span (ZMod 2) (Set.range localizedModTwo) = ⊤) :
    LinearMap.ker characterEvaluation = ⊥ :=
  LinearMap.ker_eq_bot.mpr (characterEvaluation_injective_of_span hgen)

/-- The entire image of Phi is in Nmod range, exactly the certificated right
kernel.  This conclusion genuinely uses every row relation. -/
theorem characterEvaluation_range_le_Nrange
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    LinearMap.range characterEvaluation ≤ LinearMap.range Nmod.mulVecLin := by
  rintro _ ⟨χ, rfl⟩
  exact characterEvaluation_mem_range_Nmod_of_ordinaryPi_rows χ hrows

-- Integral generation may be supplied either as surjectivity or as a span equality.
-- The transport below is only to existence of a generating set for evaluation;
-- it never asserts any completeness of the integral kernel.

/-- Generation in the literal ordinary class group is enough to make Phi
injective; its proof is independent of relations or any alleged integral
kernel generation. -/
theorem characterEvaluation_injective_of_ordinaryPi_surjective
    (hgen : Function.Surjective ordinaryPi) :
    Function.Injective characterEvaluation := by
  apply characterEvaluation_injective_of_span
  have hrange : Function.Surjective (fun x : Fin 92638 → ℤ =>
      Elkies28.ClassRankMatrix.modTwoQuot _
        (ordinaryToSmall (ordinaryPi x))) := by
    intro x
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨z, rfl⟩ := ordinaryToSmall_surjective y
    obtain ⟨c, rfl⟩ := hgen z
    exact ⟨c, rfl⟩
  have hz (x : Fin 92638 → ℤ) : Elkies28.ClassRankMatrix.modTwoQuot _
      (ordinaryToSmall (ordinaryPi x)) = ∑ j, ((x j : ZMod 2) • localizedModTwo j) := by
    rw [ordinaryPi_apply]
    simp only [map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro j hj
    change x j • localizedModTwo j = (x j : ZMod 2) • localizedModTwo j
    exact (Int.cast_smul_eq_zsmul (ZMod 2) (x j) (localizedModTwo j)).symm
  have ht : Function.Surjective
      (Fintype.linearCombination (ZMod 2) localizedModTwo) := by
    intro x
    obtain ⟨c, hc⟩ := hrange x
    refine ⟨(fun j => (c j : ZMod 2)), ?_⟩
    rw [Fintype.linearCombination_apply]
    rw [← hz c]
    exact hc
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨c, hc⟩ := ht x
  change ∑ j, c j • localizedModTwo j = x at hc
  rw [← hc]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j, rfl⟩))

/-- The same conclusion using an integral span equality, converted to the
surjectivity of the official ordinaryPi API. -/
theorem characterEvaluation_injective_of_ordinaryPi_span
    (hgen : Submodule.span ℤ (Set.range ordinaryClass) = ⊤) :
    Function.Injective characterEvaluation := by
  apply characterEvaluation_injective_of_ordinaryPi_surjective
  intro x
  have hx : x ∈ Submodule.span ℤ (Set.range ordinaryClass) := by rw [hgen]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨Pi.single j 1, by rw [ordinaryPi_apply]; simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ ha hb =>
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | smul n x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨n • a, by rw [map_zsmul, ha]⟩

/-- Raw 20+δ bound from the proven Amod right kernel; hrows is still an input. -/
theorem finrank_V0_add_finrank_ker_characterEvaluation
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      20 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) := by
  have hdual : Module.finrank (ZMod 2) ModTwoClassGroup =
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) ModTwoClassGroup) :=
    (Subspace.dual_finrank_eq (V := ModTwoClassGroup)).symm
  have hrank : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) ModTwoClassGroup) =
    Module.finrank (ZMod 2) (LinearMap.range characterEvaluation) +
      Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) := by
    change Module.finrank (ZMod 2) Character = _
    exact (LinearMap.finrank_range_add_finrank_ker characterEvaluation).symm
  rw [hdual, hrank]
  have h20 := Elkies28.K28TwoLocal.Nrange_finrank
  exact Nat.add_le_add_right
    ((Submodule.finrank_mono (characterEvaluation_range_le_Nrange hrows)).trans_eq h20) _

/-- `Nmod` parametrized its range bijectively by the twenty retained columns. -/
noncomputable def NrangeEquiv : (Fin 20 → ZMod 2) ≃ₗ[ZMod 2]
    LinearMap.range Nmod.mulVecLin :=
  LinearEquiv.ofInjective Nmod.mulVecLin Nmod_mulVec_injective

/-- The generic small matrix has rows indexed by any finite type and acts on the
*unique Nmod-representatives* of evaluated characters. -/
noncomputable def restrictOnNrange {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι (Fin 20) (ZMod 2)) :
    LinearMap.range Nmod.mulVecLin →ₗ[ZMod 2] (ι → ZMod 2) :=
  C.mulVecLin.comp NrangeEquiv.symm.toLinearMap

/-- Recommended user-facing certificate interface: C kills the Nmod representative
associated to every character.  There is no hidden guess that ordinaryPi is surjective. -/
def NSmallRestrictionCertificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι (Fin 20) (ZMod 2)) : Prop :=
  ∀ χ : Character, ∀ c : Fin 20 → ZMod 2,
    Nmod.mulVec c = characterEvaluation χ → C.mulVec c = 0

/-- Given genuine small-prime span columns, the restricted rows of Nmod give a
concrete C and kill every character satisfying the rows.  In general proving
that these columns come from true small ideals supplies hNS0 below. -/
noncomputable def smallPrimeColumnRestriction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (col : ι → Fin 92638) : Matrix ι (Fin 20) (ZMod 2) :=
  Nmod.submatrix col id

noncomputable def smallPrimeColumnCertificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (col : ι → Fin 92638) : Prop :=
  ∀ χ : Character, ∀ c : Fin 20 → ZMod 2,
    Nmod.mulVec c = characterEvaluation χ →
      ∀ v : ι, characterEvaluation χ (col v) = 0

theorem smallPrimeColumnRestriction_nsCertificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (col : ι → Fin 92638) (hzero : smallPrimeColumnCertificate col) :
    NSmallRestrictionCertificate (smallPrimeColumnRestriction col) := by
  intro χ c hc
  funext v
  change ∑ j, Nmod (col v) j * c j = 0
  have hv := hzero χ c hc v
  have hs : ∑ j, Nmod (col v) j * c j = characterEvaluation χ (col v) := by
    rw [← hc]
    rfl
  rw [hs, hv]

/-- For a witnessed genuine small prime prime class, a coordinate is literally
zero.  This corollary isolates the remaining index-to-prime class equality. -/
theorem smallPrimeColumnCertificate_of_vanishing
    {ι : Type*} [Fintype ι] [DecidableEq ι] (col : ι → Fin 92638)
    (hzero : ∀ v : ι, localizedModTwo (col v) = 0) :
    smallPrimeColumnCertificate col := by
  intro χ c _ v
  rw [characterEvaluation_apply, hzero v]
  exact map_zero χ

/-- Real localized-class vanishing supplies the small restriction directly;
no ordinary-index independence is required. -/
theorem small_prime_certificate_of_actual_small_places
    {ι : Type*} [Fintype ι] [DecidableEq ι] (col : ι → Fin 92638)
    (hsmall : ∀ v : ι, factorHeightOneSpectrumEquiv_K28.symm
      (ordinaryPrime (col v)) ∈ smallPlaces) :
    smallPrimeColumnCertificate col := by
  apply smallPrimeColumnCertificate_of_vanishing
  intro v
  exact Elkies28.K28LocalizedPrimeTransport.ordinarySmallEvaluation_eq_zero_iff_localized
    (col v) (hsmall v)

/-- A restriction is automatic on every element of the evaluated-character image. -/
theorem evaluated_mem_restriction_ker {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι (Fin 20) (ZMod 2)) (hC : NSmallRestrictionCertificate C)
    (χ : Character) (hx : characterEvaluation χ ∈ LinearMap.range Nmod.mulVecLin) :
    (⟨characterEvaluation χ, hx⟩ : LinearMap.range Nmod.mulVecLin) ∈
      LinearMap.ker (restrictOnNrange C) := by
  obtain ⟨c, hc⟩ := hx
  have heq : NrangeEquiv.symm ⟨characterEvaluation χ, ⟨c, hc⟩⟩ = c := by
    apply Nmod_mulVec_injective
    calc
      Nmod.mulVecLin (NrangeEquiv.symm ⟨characterEvaluation χ, ⟨c, hc⟩⟩) =
          (NrangeEquiv (NrangeEquiv.symm ⟨characterEvaluation χ, ⟨c, hc⟩⟩)).1 := rfl
      _ = characterEvaluation χ := congrArg Subtype.val (NrangeEquiv.apply_symm_apply _)
      _ = Nmod.mulVecLin c := hc.symm
  change C.mulVec (NrangeEquiv.symm ⟨characterEvaluation χ, ⟨c, hc⟩⟩) = 0
  rw [heq]
  exact hC χ c hc

/-- An hC-restriction reduces the already-proved 20-kernel range by rank C. -/
theorem finrank_range_characterEvaluation_add_rank_le_twenty
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι (Fin 20) (ZMod 2))
    (hC : NSmallRestrictionCertificate C)
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank (ZMod 2) (LinearMap.range characterEvaluation) +
      Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin) ≤ 20 := by
  exact Elkies28.LocalizedEvaluationBoundCore.range_finrank_add_restriction_finrank_le
    characterEvaluation Nmod.mulVecLin C.mulVecLin Nmod_mulVec_injective
    (characterEvaluation_range_le_Nrange hrows) (by
      intro χ c hc
      exact hC χ c hc.symm) |>.trans_eq Elkies28.K28TwoLocal.Nrange_finrank
  /- Earlier local version; replaced by `LocalizedEvaluationBoundCore` below.
  have hr := LinearMap.finrank_range_add_finrank_ker (restrictOnNrange C)
  rw [Elkies28.K28TwoLocal.Nrange_finrank] at hr
  have hker : Module.finrank (ZMod 2) (LinearMap.range characterEvaluation) ≤
      Module.finrank (ZMod 2) (LinearMap.ker (restrictOnNrange C)) := by
    have hdom : Module.finrank (ZMod 2) (LinearMap.range characterEvaluation) ≤
        Module.finrank (ZMod 2)
          (Submodule.comap (LinearMap.range Nmod.mulVecLin).subtype
            (LinearMap.range characterEvaluation)) := by
      let f : LinearMap.range characterEvaluation →ₗ[ZMod 2]
          Submodule.comap (LinearMap.range Nmod.mulVecLin).subtype
            (LinearMap.range characterEvaluation) :=
        { toFun := fun x => ⟨⟨x.1,
              characterEvaluation_range_le_Nrange hrows x.2⟩, x.2⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      apply LinearMap.finrank_le_finrank_of_injective (f := f)
      intro x y hxy
      apply SetCoe.ext
      exact congrArg (fun z : Submodule.comap (LinearMap.range Nmod.mulVecLin).subtype
        (LinearMap.range characterEvaluation) => z.1.1) hxy
    calc
      _ ≤ _ := hdom
      _ ≤ _ := Submodule.finrank_mono (R := ZMod 2)
        (show Submodule.comap (LinearMap.range Nmod.mulVecLin).subtype
          (LinearMap.range characterEvaluation) ≤
          LinearMap.ker (restrictOnNrange C) from by
            rintro y hy
            obtain ⟨χ, hχ⟩ := hy
            apply evaluated_mem_restriction_ker C hC χ
            have hsub : (LinearMap.range characterEvaluation :
                Submodule (ZMod 2) (Fin 92638 → ZMod 2)) ≤
                  LinearMap.range Nmod.mulVecLin :=
              characterEvaluation_range_le_Nrange hrows
            exact hsub ⟨χ, hχ⟩)
  have hrange : Module.finrank (ZMod 2) (LinearMap.range (restrictOnNrange C)) =
      Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin) := by
    have h : (LinearMap.range (restrictOnNrange C) : Submodule (ZMod 2) (ι → ZMod 2)) =
        LinearMap.range C.mulVecLin := by
      apply le_antisymm
      · apply LinearMap.range_comp_le_range
      · rintro _ ⟨x, rfl⟩
        refine ⟨NrangeEquiv x, ?_⟩
        change C.mulVec (NrangeEquiv.symm (NrangeEquiv x)) = C.mulVec x
        rw [LinearEquiv.symm_apply_apply]
    rw [h]
  omega
  -/

/-- **Requested conditional 15+δ bound.** Five independent small-prime
constraints are an explicit hypothesis, not inferred from the large kernel rank. -/
theorem finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι (Fin 20) (ZMod 2))
    (hC : NSmallRestrictionCertificate C)
    (hrank : 5 ≤ Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin))
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) := by
  have h := finrank_range_characterEvaluation_add_rank_le_twenty C hC hrows
  have hdual : Module.finrank (ZMod 2) ModTwoClassGroup =
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) ModTwoClassGroup) :=
    (Subspace.dual_finrank_eq (V := ModTwoClassGroup)).symm
  have hrank : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) ModTwoClassGroup) =
    Module.finrank (ZMod 2) (LinearMap.range characterEvaluation) +
      Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) := by
    change Module.finrank (ZMod 2) Character = _
    exact (LinearMap.finrank_range_add_finrank_ker characterEvaluation).symm
  rw [hdual, hrank]
  omega

/-- This wrapper contains only input transport; all ordinary rows remain inputs. -/
theorem finrank_V0_le_fifteen_add_ker_of_actual_small_places
    {ι : Type*} [Fintype ι] [DecidableEq ι] (col : ι → Fin 92638)
    (hsmall : ∀ v : ι, factorHeightOneSpectrumEquiv_K28.symm
      (ordinaryPrime (col v)) ∈ smallPlaces)
    (hrank : 5 ≤ Module.finrank (ZMod 2)
      (LinearMap.range (smallPrimeColumnRestriction col).mulVecLin))
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation _
    (smallPrimeColumnRestriction_nsCertificate col
      (small_prime_certificate_of_actual_small_places col hsmall)) hrank hrows

/-- The same exact transport implies an immediate version taking the restriction
restriction matrix as a direct coefficient certificate. -/
theorem finrank_V0_le_fifteen_add_ker_of_small_prime_cokernel
    {ι : Type*} [Fintype ι] [DecidableEq ι] (col : ι → Fin 92638)
    (hsmall : ∀ v : ι, factorHeightOneSpectrumEquiv_K28.symm
      (ordinaryPrime (col v)) ∈ smallPlaces)
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0)
    (hrank : Function.Injective (smallPrimeColumnRestriction col).mulVecLin) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) := by
  apply finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation _
    (smallPrimeColumnRestriction_nsCertificate col
      (small_prime_certificate_of_actual_small_places col hsmall)) _ hrows
  rw [LinearMap.finrank_range_of_inj hrank]
  simp

theorem finrank_V0_le_fifteen_add_ker_of_smallPrimeColumns
    {ι : Type*} [Fintype ι] [DecidableEq ι] (col : ι → Fin 92638)
    (hzero : ∀ v : ι, localizedModTwo (col v) = 0)
    (hrank : 5 ≤ Module.finrank (ZMod 2)
      (LinearMap.range (smallPrimeColumnRestriction col).mulVecLin))
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤
      15 + Module.finrank (ZMod 2) (LinearMap.ker characterEvaluation) :=
  finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation _
      (smallPrimeColumnRestriction_nsCertificate _
        (smallPrimeColumnCertificate_of_vanishing _ hzero)) hrank hrows

/-- If hgen is supplied, δ=0 follows rather than being silently set to zero. -/
theorem finrank_V0_le_fifteen
    {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι (Fin 20) (ZMod 2))
    (hC : NSmallRestrictionCertificate C)
    (hrank : 5 ≤ Module.finrank (ZMod 2) (LinearMap.range C.mulVecLin))
    (hrows : ∀ i, ordinaryPi (FullData.A.row i) = 0)
    (hgen : Submodule.span (ZMod 2) (Set.range localizedModTwo) = ⊤) :
    Module.finrank (ZMod 2) ModTwoClassGroup ≤ 15 := by
  have h := finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation C hC hrank hrows
  rw [characterEvaluation_ker_eq_bot_of_span hgen] at h
  simpa using h

end
end Elkies28.K28LocalizedMod2Bound

#print sig Elkies28.K28LocalizedMod2Bound.finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation
#print sig Elkies28.K28LocalizedMod2Bound.finrank_V0_le_fifteen
#print axioms Elkies28.K28LocalizedMod2Bound.finrank_V0_le_fifteen_add_finrank_ker_characterEvaluation
#print axioms Elkies28.K28LocalizedMod2Bound.finrank_V0_le_fifteen
