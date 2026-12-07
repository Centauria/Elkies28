import AnalyticInterface
import Lib.Analytic.Landau

/-!
# Pole-removed abelian factorization and the Landau route

This is a general interface lemma, not the Elkies28 rank theorem and not the
quadratic-character collapse.  Starting with the pinned abelian Dedekind-zeta
factorization on `1 < s.re`, we continue the product of *entire* pole-removed
functions to `ℂ`.  The second theorem records the exact nonvanishing input used
by the half-plane/Landau route: only the pole-removed Dedekind zeta function of
the top field is needed.  No nonvanishing theorem for an individual nonprincipal
character is assumed.  Extracting that individual factor still requires the
separate degree-two character-product collapse.
-/

open Complex Filter Finset NumberField Real Set Topology
open scoped Classical Pointwise NumberField

namespace ElkiesQuadraticLandauBridge

noncomputable section

open ElkiesAnalyticInterface
open New

private lemma differentiable_finset_prod {ι : Type*} (t : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ t, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun z ↦ ∏ i ∈ t, f i z) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hmul : (fun z ↦ ∏ i ∈ insert a t, f i z) =
        fun z ↦ f a z * ∏ i ∈ t, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The pinned abelian factorization, after multiplying both Dedekind zeta
functions by `s - 1`, extends from `1 < s.re` to an identity of entire functions.

The `let` instance binders and the quantifier order are deliberately the same as
in `New.dedekindZeta_eq_mul_prod_artinHeckeL`, except that the final identity is
now valid for every complex `s`. -/
theorem P_eq_P_mul_prod_artinHeckeL
    {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)] :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∀ s : ℂ,
      P H s = P F s *
        ∏ ψ ∈ Finset.univ.filter
            (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ ≠ 1),
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) s := by
  intro hFinG hFintypeHom s
  let A : ℂ → ℂ := fun z ↦
    ∏ ψ ∈ Finset.univ.filter
        (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ ≠ 1),
      New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) z
  have hA_diff : Differentiable ℂ A := by
    apply differentiable_finset_prod
    intro ψ hψ
    exact New.QZChar.differentiable_artinHeckeL _
  have hev : P H =ᶠ[𝓝 (2 : ℂ)] fun z ↦ P F z * A z := by
    filter_upwards [(isOpen_re_gt 1).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [ElkiesAnalyticInterface.P_series hz, ElkiesAnalyticInterface.P_series hz]
    rw [New.dedekindZeta_eq_mul_prod_artinHeckeL U z hz]
    dsimp only [A]
    ring
  have heq : Set.EqOn (P H) (fun z ↦ P F z * A z) Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ElkiesAnalyticInterface.P_analytic
      ((ElkiesAnalyticInterface.P_analytic.mul
        (hA_diff.differentiableOn.analyticOnNhd isOpen_univ)))
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) hev
  exact heq (Set.mem_univ s)

/-- **No separate character-strip premise for the product.**  If the
pole-removed Dedekind zeta function of the top field is nonzero on
`1 / 2 < s.re`, then the complete nonprincipal Artin–Hecke product is nonzero
there as well.  This is a consequence of the entire product identity above;
Landau's lemma is not invoked on any individual character. -/
theorem prod_artinHeckeL_ne_zero_of_top_halfplane
    {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (hH : ∀ {ρ : ℂ}, 1 / 2 < ρ.re → P H ρ ≠ 0) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∀ {s : ℂ}, 1 / 2 < s.re →
      (∏ ψ ∈ Finset.univ.filter
          (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ ≠ 1),
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) s) ≠ 0 := by
  intro hFinG hFintypeHom s hs hprod
  apply hH hs
  rw [P_eq_P_mul_prod_artinHeckeL U s, hprod, mul_zero]

/-- The individual-factor strengthening of
`prod_artinHeckeL_ne_zero_of_top_halfplane`.  It applies to every nonprincipal
character of every abelian quotient cut out by `U`; no degree-two hypothesis is
used.  Identifying such a factor with a particular BDF class character remains
an explicit class-field-theory dictionary obligation. -/
theorem artinHeckeL_ne_zero_of_top_halfplane
    {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (hH : ∀ {ρ : ℂ}, 1 / 2 < ρ.re → P H ρ ≠ 0)
    {ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hψ : ψ ≠ 1) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∀ {s : ℂ}, 1 / 2 < s.re → New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) s ≠ 0 := by
  intro hFinG hFintypeHom s hs
  have hprod := prod_artinHeckeL_ne_zero_of_top_halfplane U hH hs
  exact Finset.prod_ne_zero_iff.1 hprod ψ
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ⟩)

/-- **Critical-line consequence for every nonprincipal abelian factor.**  A zero
of the factor makes the full product, hence `P H`, vanish.  The pinned completed
Dedekind functional equation and its right-half-plane continuation interface
then put the zero on `Re = 1 / 2`.  This does not invoke `P_eq_mul_Z` globally. -/
theorem artinHeckeL_re_eq_half_of_top_halfplane
    {F H : Type} [Field F] [EmbeddedNumberField F]
    [Field H] [EmbeddedNumberField H] [Algebra F H] [IsScalarTower F H Ω] [IsGalois F H]
    (U : OpenSubgroup Gal(Ω/F)) [U.toSubgroup.Normal] [IsProGalois U.toSubgroup H Ω]
    [IsMulCommutative (Gal(Ω/F) ⧸ U.toSubgroup)]
    (hH : ∀ {ρ : ℂ}, 1 / 2 < ρ.re → P H ρ ≠ 0)
    {ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ} (hψ : ψ ≠ 1) :
    let _ : Finite (Gal(Ω/F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ) := Fintype.ofFinite _
    ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
      New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) ρ = 0 → ρ.re = 1 / 2 := by
  intro hFinG hFintypeHom ρ hρ0 hρ1 hzero
  have hmem : ψ ∈ Finset.univ.filter
      (fun ψ : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ ψ ≠ 1) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ⟩
  have hprod : (∏ η ∈ Finset.univ.filter
      (fun η : (Gal(Ω/F) ⧸ U.toSubgroup) →* Multiplicative QZ ↦ η ≠ 1),
      New.QZChar.artinHeckeL (New.pullbackQZChar U η) ρ) = 0 :=
    Finset.prod_eq_zero hmem hzero
  have hpzero : P H ρ = 0 := by
    rw [P_eq_P_mul_prod_artinHeckeL U ρ, hprod, mul_zero]
  have hne1 : ρ ≠ 1 := by
    intro h
    rw [h] at hρ1
    norm_num at hρ1
  let ΛH := (New.exists_completedDedekindZeta_fe H).choose
  have hp := ElkiesAnalyticInterface.P_eq_mul_Z (F := H) ΛH
    (New.exists_completedDedekindZeta_fe H).choose_spec.1
    (New.exists_completedDedekindZeta_fe H).choose_spec.2.2 hρ0 hne1
  rw [hpzero] at hp
  have hZ : ElkiesAnalyticInterface.Zc H ΛH ρ = 0 :=
    (mul_eq_zero.mp hp.symm).resolve_left (sub_ne_zero.mpr hne1)
  exact ElkiesAnalyticInterface.dedekind_criticalStrip_of_pinned (F := H)
    hH hρ0 hρ1 hZ

#check @P_eq_P_mul_prod_artinHeckeL
#check @prod_artinHeckeL_ne_zero_of_top_halfplane
#check @artinHeckeL_ne_zero_of_top_halfplane
#check @artinHeckeL_re_eq_half_of_top_halfplane
#print axioms P_eq_P_mul_prod_artinHeckeL
#print axioms prod_artinHeckeL_ne_zero_of_top_halfplane
#print axioms artinHeckeL_ne_zero_of_top_halfplane
#print axioms artinHeckeL_re_eq_half_of_top_halfplane
#print axioms New.IsPolar.landau

end
end ElkiesQuadraticLandauBridge
