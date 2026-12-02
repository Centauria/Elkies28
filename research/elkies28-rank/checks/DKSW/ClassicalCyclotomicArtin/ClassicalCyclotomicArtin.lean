import New.Reduction.Zeros.PrimeError
import Lib.Analytic.AbelianDedekindZeta

/-!
# Cyclotomic Artin--Dirichlet comparison with modulus depletion

For a character of `(ZMod M)ˣ` with values in `Multiplicative QZ`, we construct
its continuous Galois character through the cyclotomic character and its usual
Dirichlet character.  The primitive Artin Euler product, depleted at the
finite places dividing `M`, is identified with the Dirichlet `L`-function of
that possibly imprimitive modulus-`M` character.  No primitivity or
faithfulness assumption is made.
-/

noncomputable section

namespace New.OddPart

open Complex Filter Finset NumberField Real Set Topology
open New New.QZChar
open scoped Classical Pointwise

variable {M : ℕ} [NeZero M]

/-- A finite-place characterization over `Q`, with no choice of a generator of
an ideal: the places containing a natural integer are exactly those whose
residue characteristic divides it. -/
lemma natCast_mem_finPlace_rat_iff (v : FinPlace ℚ) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ v.q ∣ n := by
  constructor
  · intro hn
    have hdvd : (v.q : ℤ) ∣ Algebra.norm ℤ (n : 𝓞 ℚ) :=
      Ideal.absNorm_dvd_norm_of_mem hn
    have hnorm : Algebra.norm ℤ (n : 𝓞 ℚ) = (n : ℤ) := by
      rw [show (n : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (n : ℤ) by simp,
        Algebra.norm_algebraMap, RingOfIntegers.rank, Module.finrank_self, pow_one]
    rw [hnorm] at hdvd
    exact_mod_cast hdvd
  · rintro ⟨k, rfl⟩
    have hmul : ((v.q * k : ℕ) : 𝓞 ℚ) = (v.q : 𝓞 ℚ) * (k : 𝓞 ℚ) := by simp
    rw [hmul]
    exact v.asIdeal.mul_mem_right _ v.asIdeal.absNorm_mem

/-- The continuous character of `Gal(Qbar/Q)` obtained from a character of the
units modulo `M`, via the mod-`M` cyclotomic character. -/
noncomputable def cyclotomicQZChar (ψ : (ZMod M)ˣ →* Multiplicative QZ) :
    QZChar Gal(Ω/ℚ) :=
  let f := ψ.comp (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M)
  have hle : (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker ≤ f.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    simp [f, hg]
  have hopen : IsOpen (f.ker : Set Gal(Ω/ℚ)) :=
    Subgroup.isOpen_mono hle isOpen_ker_cyclotomicCharMod.out
  ⟨fun g ↦ (f g).toAdd,
    Continuous.comp (by fun_prop) (Continuous.of_isOpen_ker f hopen),
    by simp [f]⟩

@[simp] lemma toHom_cyclotomicQZChar (ψ : (ZMod M)ˣ →* Multiplicative QZ)
    (g : Gal(Ω/ℚ)) :
    QZChar.toHom (cyclotomicQZChar ψ) g = ψ (cyclotomicCharMod Ω M g) := rfl

/-- The usual Dirichlet character associated to a `Q/Z`-valued character of
`(ZMod M)ˣ`, using `exp(2πi ·)` on its values and extension by zero. -/
noncomputable def cyclotomicDirichletCharacter (ψ : (ZMod M)ˣ →* Multiplicative QZ) :
    DirichletCharacter ℂ M :=
  MulChar.ofUnitHom (qzToComplex.comp ψ)

@[simp] lemma cyclotomicDirichletCharacter_apply_unit
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (u : (ZMod M)ˣ) :
    cyclotomicDirichletCharacter ψ (u : ZMod M) = (qzToComplex (ψ u) : ℂ) := by
  exact MulChar.ofUnitHom_coe _ _

lemma cyclotomicQZChar_eq_zero_iff (ψ : (ZMod M)ˣ →* Multiplicative QZ) :
    cyclotomicQZChar ψ = 0 ↔ ψ = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro u
    obtain ⟨g, hg⟩ := cyclotomicCharMod_surjective M u
    have hev := congrArg (fun η : QZChar Gal(Ω/ℚ) ↦ QZChar.toHom η g) h
    have hzero : QZChar.toHom (0 : QZChar Gal(Ω/ℚ)) g = 1 := rfl
    have hval : ψ (cyclotomicCharMod Ω M g) = 1 := hev.trans hzero
    rw [← hg]
    exact hval
  · rintro rfl
    apply Subtype.ext
    funext g
    rfl

lemma cyclotomicDirichletCharacter_eq_one_iff (ψ : (ZMod M)ˣ →* Multiplicative QZ) :
    cyclotomicDirichletCharacter ψ = 1 ↔ ψ = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro u
    apply qzToComplex_injective
    apply Units.ext
    have hev := congrArg (fun χ : DirichletCharacter ℂ M ↦ χ (u : ZMod M)) h
    simpa [MulChar.one_apply u.isUnit] using hev
  · rintro rfl
    apply MulChar.equivToUnitHom.injective
    apply MonoidHom.ext
    intro u
    apply Units.ext
    simp [cyclotomicDirichletCharacter]

/-- The local coefficient in the primitive Artin Euler product. -/
noncomputable def artinEulerCoeff (χ : QZChar Gal(Ω/ℚ)) (v : FinPlace ℚ) : ℂ :=
  if inertiaGroup Gal(Ω/ℚ) (placeOver v) ≤ QZChar.ker χ then
    (qzToComplex (QZChar.toHom χ
      ((v.isPlaceOver_placeOver).exists_isFrob Gal(Ω/ℚ)).choose) : ℂ)
  else 0

lemma norm_artinEulerCoeff_le_one (χ : QZChar Gal(Ω/ℚ)) (v : FinPlace ℚ) :
    ‖artinEulerCoeff χ v‖ ≤ 1 := by
  rw [artinEulerCoeff]
  split_ifs <;> simp [norm_qzToComplex]

/-- The finite set of rational finite places containing `M`. -/
noncomputable def modulusPlaces (M : ℕ) [NeZero M] : Set (FinPlace ℚ) :=
  {v | (M : 𝓞 ℚ) ∈ v.asIdeal}

lemma modulusPlaces_finite : (modulusPlaces M).Finite := by
  exact finite_natCast_mem M

lemma mem_modulusPlaces_iff (v : FinPlace ℚ) :
    v ∈ modulusPlaces M ↔ v.q ∣ M := by
  exact natCast_mem_finPlace_rat_iff v M

/-- The modulus-depletion factor of the primitive Artin Euler product. -/
noncomputable def artinDepletion (M : ℕ) [NeZero M]
    (χ : QZChar Gal(Ω/ℚ)) (s : ℂ) : ℂ :=
  ∏ v ∈ (modulusPlaces_finite (M := M)).toFinset,
    (1 - artinEulerCoeff χ v * (v.q : ℂ) ^ (-s))

/-- At a rational prime, erasing the modulus places from the primitive Artin
coefficient gives exactly `χ(Nv)`.  This statement includes ramified places,
 imprimitive Dirichlet characters, and characters with nontrivial kernel. -/
lemma indicator_artinEulerCoeff_cyclotomic (ψ : (ZMod M)ˣ →* Multiplicative QZ)
    (v : FinPlace ℚ) :
    (modulusPlaces M)ᶜ.indicator (artinEulerCoeff (cyclotomicQZChar ψ)) v =
      normRayClassChar ℚ (cyclotomicDirichletCharacter ψ) v.asIdeal := by
  rw [normRayClassChar_apply, if_neg v.ne_bot]
  by_cases hv : v ∈ modulusPlaces M
  · have hvq : v.q ∣ M := (mem_modulusPlaces_iff v).1 hv
    have hnonunit : ¬IsUnit (v.q : ZMod M) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      have hg := hcop.gcd_eq_one
      rw [Nat.gcd_eq_left hvq] at hg
      exact v.one_lt_q.ne' hg
    rw [Set.indicator_of_notMem (not_not_intro hv)]
    exact (MulChar.map_nonunit _ hnonunit).symm
  · have hvq : ¬v.q ∣ M := fun h ↦ hv ((mem_modulusPlaces_iff v).2 h)
    rw [Set.indicator_of_mem hv]
    change (M : 𝓞 ℚ) ∉ v.asIdeal at hv
    have hM : (placeOver v).valuation (M : Ω) = 1 :=
      v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv
    have hunr : inertiaGroup Gal(Ω/ℚ) (placeOver v) ≤
        QZChar.ker (cyclotomicQZChar ψ) := by
      intro g hg
      rw [QZChar.mem_ker_iff]
      have hcyc := cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg hM
      change (ψ (cyclotomicCharMod Ω M g)).toAdd = 0
      rw [hcyc, map_one]
      rfl
    rw [artinEulerCoeff, if_pos hunr]
    let φ := ((v.isPlaceOver_placeOver).exists_isFrob Gal(Ω/ℚ)).choose
    have hφ : IsFrob (placeOver v) v.q φ :=
      ((v.isPlaceOver_placeOver).exists_isFrob Gal(Ω/ℚ)).choose_spec
    have hsup : v.asIdeal ⊔ Ideal.span {(M : 𝓞 ℚ)} = ⊤ := by
      by_contra hne
      have hle := v.isMaximal.eq_of_le hne le_sup_left
      exact hv (hle ▸ (le_sup_right : Ideal.span {(M : 𝓞 ℚ)} ≤
        v.asIdeal ⊔ Ideal.span {(M : 𝓞 ℚ)}) (Ideal.subset_span rfl))
    have hcop : v.q.Coprime M :=
      ((sup_span_natCast_eq_top_iff_coprime v.ne_bot).1 hsup).symm
    let u : (ZMod M)ˣ := ZMod.unitOfCoprime v.q hcop
    have hcyclotomic : cyclotomicCharMod Ω M φ = u := by
      apply Units.ext
      simpa [u, ZMod.coe_unitOfCoprime] using hφ.cyclotomicCharMod_eq hM
    rw [toHom_cyclotomicQZChar, hcyclotomic]
    change (qzToComplex (ψ u) : ℂ) = cyclotomicDirichletCharacter ψ (v.q : ZMod M)
    rw [show (v.q : ZMod M) = (u : ZMod M) by simp [u, ZMod.coe_unitOfCoprime],
      cyclotomicDirichletCharacter_apply_unit]


/-- The usual completely multiplicative ideal hom underlying a ray-class
character over `Q`. -/
noncomputable def rayClassMonoidHom (χ : DirichletCharacter ℂ M) : Ideal (𝓞 ℚ) →* ℂ where
  toFun := normRayClassChar ℚ χ
  map_one' := by
    rw [Ideal.one_eq_top]
    exact (normRayClassChar ℚ χ).map_top'
  map_mul' := (normRayClassChar ℚ χ).map_mul'

/-- The Dirichlet `L`-series as the Euler product of `χ(Nv)`. -/
lemma dirichlet_LFunction_eq_eulerProd (ψ : (ZMod M)ˣ →* Multiplicative QZ)
    (hψ : ψ ≠ 1) {x : ℝ} (hx : 1 < x) :
    (cyclotomicDirichletCharacter ψ).LFunction (x : ℂ) =
      eulerProd (fun v : FinPlace ℚ ↦
        normRayClassChar ℚ (cyclotomicDirichletCharacter ψ) v.asIdeal) x := by
  let χ := cyclotomicDirichletCharacter ψ
  have hχ : χ ≠ 1 := fun h ↦ hψ ((cyclotomicDirichletCharacter_eq_one_iff ψ).1 h)
  have hprin : ¬(normRayClassChar ℚ χ).IsPrincipal := by
    rw [normRayClassChar_rat_isPrincipal_iff]
    exact hχ
  have hent := isEntireRayHeckeL_norm_rat χ
  rw [if_neg hχ] at hent
  have hs : 1 < (x : ℂ).re := by exact_mod_cast hx
  have hseries := hent.2 (x : ℂ) hs
  rw [if_neg hprin, one_mul] at hseries
  let χhom := rayClassMonoidHom χ
  have hnorm : ∀ I : Ideal (𝓞 ℚ), ‖χhom I‖ ≤ 1 := by
    intro I
    by_cases hI : I = ⊥
    · subst I
      simp [χhom, rayClassMonoidHom, normRayClassChar_apply]
    · change ‖normRayClassChar ℚ χ I‖ ≤ 1
      rw [normRayClassChar_apply, ite_eq_right hI]
      exact χ.norm_le_one _
  have hsum := hasSum_eulerProd χhom hnorm hx
  have hsum' : (∑' I : Ideal (𝓞 ℚ),
      normRayClassChar ℚ χ I * (I.absNorm : ℂ) ^ (-(x : ℂ))) =
      eulerProd (fun v : FinPlace ℚ ↦ normRayClassChar ℚ χ v.asIdeal) x := by
    simpa [χhom, rayClassMonoidHom] using hsum.tsum_eq
  exact hseries.trans hsum'

/-- On the real convergence half-line, the primitive Artin Euler product times
its complete modulus-`M` depletion is the possibly-imprimitive Dirichlet
`L`-function. -/
lemma artinDepletion_mul_artinHeckeL_eq_dirichlet_real
    (ψ : (ZMod M)ˣ →* Multiplicative QZ) (hψ : ψ ≠ 1) {x : ℝ} (hx : 1 < x) :
    artinDepletion M (cyclotomicQZChar ψ) (x : ℂ) *
        QZChar.artinHeckeL (cyclotomicQZChar ψ) (x : ℂ) =
      (cyclotomicDirichletCharacter ψ).LFunction (x : ℂ) := by
  have hζ : cyclotomicQZChar ψ ≠ 0 :=
    fun h ↦ hψ ((cyclotomicQZChar_eq_zero_iff ψ).1 h)
  have hartin := QZChar.artinHeckeL_eq_eulerProd hζ hx
  change QZChar.artinHeckeL (cyclotomicQZChar ψ) (x : ℂ) =
    eulerProd (artinEulerCoeff (cyclotomicQZChar ψ)) x at hartin
  have herase := (eulerProd_erase
    (a := artinEulerCoeff (cyclotomicQZChar ψ))
    (norm_artinEulerCoeff_le_one (cyclotomicQZChar ψ))
    (modulusPlaces_finite (M := M)).toFinset).2.2 x hx
  have hcoe : (↑(modulusPlaces_finite (M := M)).toFinset : Set (FinPlace ℚ)) =
      modulusPlaces M := modulusPlaces_finite.coe_toFinset
  rw [hcoe] at herase
  have hfun : (modulusPlaces M)ᶜ.indicator (artinEulerCoeff (cyclotomicQZChar ψ)) =
      (fun v : FinPlace ℚ ↦
        normRayClassChar ℚ (cyclotomicDirichletCharacter ψ) v.asIdeal) := by
    funext v
    exact indicator_artinEulerCoeff_cyclotomic ψ v
  rw [hfun] at herase
  change eulerProd (fun v : FinPlace ℚ ↦
      normRayClassChar ℚ (cyclotomicDirichletCharacter ψ) v.asIdeal) x =
    eulerProd (artinEulerCoeff (cyclotomicQZChar ψ)) x *
      artinDepletion M (cyclotomicQZChar ψ) (x : ℂ) at herase
  calc
    _ = QZChar.artinHeckeL (cyclotomicQZChar ψ) (x : ℂ) *
        artinDepletion M (cyclotomicQZChar ψ) (x : ℂ) := mul_comm _ _
    _ = eulerProd (artinEulerCoeff (cyclotomicQZChar ψ)) x *
        artinDepletion M (cyclotomicQZChar ψ) (x : ℂ) := by rw [hartin]
    _ = eulerProd (fun v : FinPlace ℚ ↦
        normRayClassChar ℚ (cyclotomicDirichletCharacter ψ) v.asIdeal) x := herase.symm
    _ = (cyclotomicDirichletCharacter ψ).LFunction (x : ℂ) :=
      (dirichlet_LFunction_eq_eulerProd ψ hψ hx).symm

end New.OddPart
