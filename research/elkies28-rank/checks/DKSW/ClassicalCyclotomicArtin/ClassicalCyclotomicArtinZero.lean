import ClassicalCyclotomicArtin

/-!
# The cyclotomic Artin--Dirichlet comparison at `s = 0`

This file continues the real Euler-product comparison of
`ClassicalCyclotomicArtin.lean` to zero by the identity principle.  The real
sequence used for accumulation is explicit; no analyticity statement for the
real-only `eulerProd` is invented.
-/

noncomputable section

namespace New.OddPart

open Complex Filter Finset NumberField Real Set Topology
open New New.QZChar
open scoped Classical Pointwise

variable {M : ℕ} [NeZero M]

lemma differentiable_artinDepletion (χ : QZChar Gal(Ω/ℚ)) :
    Differentiable ℂ (artinDepletion M χ) := by
  unfold artinDepletion
  have hq (v : FinPlace ℚ) : (v.q : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans v.one_lt_q).ne'
  fun_prop (disch := aesop)

/-- The primitive Artin `L`-function multiplied by its complete modulus
depletion. -/
noncomputable def depletedCyclotomicArtinL (ψ : (ZMod M)ˣ →* Multiplicative QZ) :
    ℂ → ℂ := fun s ↦
  artinDepletion M (cyclotomicQZChar ψ) s * QZChar.artinHeckeL (cyclotomicQZChar ψ) s

lemma differentiable_depletedCyclotomicArtinL (ψ : (ZMod M)ˣ →* Multiplicative QZ) :
    Differentiable ℂ (depletedCyclotomicArtinL ψ) := by
  exact (differentiable_artinDepletion (M := M) (cyclotomicQZChar ψ)).mul
    (QZChar.differentiable_artinHeckeL (cyclotomicQZChar ψ))

/-- The modulus-depleted primitive Artin value at zero equals the Dirichlet
value of the associated possibly-imprimitive modulus-`M` character. -/
theorem depletedCyclotomicArtinL_zero_eq_dirichlet
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (hψ : ψ ≠ 1) :
    depletedCyclotomicArtinL ψ 0 = (cyclotomicDirichletCharacter ψ).LFunction 0 := by
  let χ := cyclotomicDirichletCharacter ψ
  have hχ : χ ≠ 1 := fun h ↦ hψ ((cyclotomicDirichletCharacter_eq_one_iff ψ).1 h)
  let f := depletedCyclotomicArtinL ψ
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) 1).isPreconnected
  have hclosure : (2 : ℂ) ∈ closure ({z | f z = χ.LFunction z} \ {2}) := by
    let r : ℕ → ℝ := fun n ↦ 2 + 1 / ((n : ℝ) + 1)
    let z : ℕ → ℂ := fun n ↦ (r n : ℂ)
    have hreal : Tendsto r atTop (𝓝 (2 : ℝ)) := by
      have hconst : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
      have h := hconst.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [r] using h
    have hz : Tendsto z atTop (𝓝 (2 : ℂ)) := by
      simpa [z] using hreal.ofReal
    apply mem_closure_of_tendsto hz
    filter_upwards [] with n
    constructor
    · change f (z n) = χ.LFunction (z n)
      have hx : 1 < r n := by
        have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        dsimp [r]
        linarith
      simpa [f, z, depletedCyclotomicArtinL, χ] using
        artinDepletion_mul_artinHeckeL_eq_dirichlet_real ψ hψ hx
    · simp only [Set.mem_singleton_iff]
      intro heq
      have hr : r n = 2 := Complex.ofReal_injective (by simpa [z] using heq)
      have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [r] at hr
      linarith
  have heq := (differentiable_depletedCyclotomicArtinL ψ).differentiableOn.analyticOnNhd
    isOpen_compl_singleton |>.eqOn_of_preconnected_of_mem_closure
      ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
        isOpen_compl_singleton) hconn (by simp) hclosure
  change f 0 = χ.LFunction 0
  exact heq (by simp)

/-- Unabbreviated form of the zero comparison: the finite product of primitive
Artin Euler factors at all modulus places multiplies the primitive Artin value. -/
theorem artinDepletion_mul_artinHeckeL_zero_eq_dirichlet
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (hψ : ψ ≠ 1) :
    artinDepletion M (cyclotomicQZChar ψ) 0 *
        QZChar.artinHeckeL (cyclotomicQZChar ψ) 0 =
      (cyclotomicDirichletCharacter ψ).LFunction 0 := by
  exact depletedCyclotomicArtinL_zero_eq_dirichlet ψ hψ

end New.OddPart

#print axioms New.OddPart.differentiable_artinDepletion
#print axioms New.OddPart.depletedCyclotomicArtinL_zero_eq_dirichlet
#print axioms New.OddPart.artinDepletion_mul_artinHeckeL_zero_eq_dirichlet
