import ClassicalJacobiOrbit

noncomputable section

/-!
# Jacobi units in the rational cyclotomic fixed field

At level `M`, a Jacobi-family value lies in the fixed field of
`ker (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M)` over `Q`.  We construct its unit there and derive the
normalized order formula at a completely split place.  The splitting calculation is
proved from `p ≡ 1 [MOD M]`, using inertia and Frobenius, rather than postulated.
-/

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

/-- The rational cyclotomic fixed field at level `M`. -/
abbrev rationalCyclotomicField (M : ℕ) [NeZero M] : IntermediateField ℚ Ω :=
  fixedFieldOf (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker

instance embeddedNumberField_rationalCyclotomicField (M : ℕ) [NeZero M] :
    New.EmbeddedNumberField (rationalCyclotomicField M) := {}

variable {p c M : ℕ} [hp : Fact p.Prime] [NeZero M] {B : ClosurePlace}
  {J : QZ → DiscreteUnits Ω}

/-- The full-rational Galois formula makes a Jacobi value rational-cyclotomic. -/
lemma jacobi_mem_rationalCyclotomicField
    (hJ : IsJacobiFamily p B c M J) {x : QZ} (hx : M • x = 0) :
    (J x).toMul.val ∈ rationalCyclotomicField M := by
  change ∀ σ : (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker, σ • (J x).toMul.val = (J x).toMul.val
  intro σ
  have hfix := galUnitsRep_jacobi_eq_of_cyclotomicCharMod_eq_one hJ hx σ.1 σ.2
  exact congrArg (fun y : DiscreteUnits Ω ↦ y.toMul.val) hfix

/-- The Jacobi value as a unit of the rational cyclotomic fixed field. -/
noncomputable def jacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c M J) {x : QZ} (hx : M • x = 0) :
    (rationalCyclotomicField M)ˣ :=
  Units.mk0 ⟨(J x).toMul.val, jacobi_mem_rationalCyclotomicField hJ hx⟩ (by
    intro hzero
    exact (J x).toMul.ne_zero (congrArg Subtype.val hzero))

@[simp] lemma coe_jacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c M J) {x : QZ} (hx : M • x = 0) :
    (((jacobiRationalCyclotomicUnit hJ hx : rationalCyclotomicField M) :
      rationalCyclotomicField M) : Ω) = (J x).toMul.val := rfl

lemma ofBase_jacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c M J) {x : QZ} (hx : M • x = 0) :
    DiscreteUnits.ofBase (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker Ω
      (.ofMul (jacobiRationalCyclotomicUnit hJ hx)) = J x := by
  ext
  rfl

/-- Every complex embedding has absolute value one on the rational-cyclotomic unit. -/
lemma norm_jacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c M J) {x : QZ} (hx : M • x = 0)
    (φ : rationalCyclotomicField M →+* ℂ) :
    ‖φ (jacobiRationalCyclotomicUnit hJ hx : rationalCyclotomicField M)‖ = 1 := by
  rw [← lift_algebraMap_apply Ω φ]
  exact hJ.norm_eq_one hx _

/-- If `p ≡ 1 mod M`, with `M` a unit at `A`, the decomposition group above the
rational prime `p` lies in the level-`M` cyclotomic kernel. -/
lemma decompGroup_le_cyclotomicKer_of_modEq_one {A : ClosurePlace}
    (hA : IsPlaceOver A (ratPlace hp.out)) (hpM : p ≡ 1 [MOD M])
    (hMA : A.valuation (M : Ω) = 1) :
    decompGroup Gal(Ω/ℚ) A ≤ (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker := by
  obtain ⟨σ, hσ⟩ := hA.exists_isFrob Gal(Ω/ℚ)
  have hσp : IsFrob A p σ := by simpa [q_ratPlace] using hσ
  apply hA.decompGroup_le hσ (isOpen_ker_cyclotomicCharMod (Γ := Gal(Ω/ℚ)) (N := M)).out
  · exact fun _ hI ↦ cyclotomicCharMod_eq_one_of_mem_inertiaGroup hI hMA
  · exact (hσp.mem_ker_cyclotomicCharMod_iff hMA).2 hpM

/-- Normalized order of the rational-cyclotomic Jacobi unit at any place above the
split rational prime `p`.  The equality is an integer, not merely an ambient integer
logarithm or a valuation at one chosen place of the algebraic closure. -/
lemma neg_log_valuation_jacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c M J) (hB : B.valuation (p : Ω) < 1)
    {x : QZ} (hx : M • x = 0)
    {A : ClosurePlace} {w : FinPlace (rationalCyclotomicField M)}
    (hA : IsPlaceOver A (ratPlace hp.out)) (hAw : IsPlaceOver A w)
    (hpM : p ≡ 1 [MOD M]) (hMA : A.valuation (M : Ω) = 1) :
    ∃ a : ℕ, -((w.valuation (rationalCyclotomicField M)
      (jacobiRationalCyclotomicUnit hJ hx : rationalCyclotomicField M)).log : ℤ) =
      floorDiff c (a • x) := by
  have hdecomp := decompGroup_le_cyclotomicKer_of_modEq_one hA hpM hMA
  have hord : ordRat (rationalCyclotomicField M) A = ordRat ℚ A := by
    simpa only [rationalCyclotomicField] using
      ((hA.ramification_in_tower (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker hAw).1 hdecomp).2
  have hbase := hAw.ordRat_ofBase
    (Γ := (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker)
    (jacobiRationalCyclotomicUnit hJ hx)
  rw [ofBase_jacobiRationalCyclotomicUnit, hord] at hbase
  have hAp : A.valuation (p : Ω) < 1 := by
    simpa [q_ratPlace] using hA.valuation_q_lt_one
  obtain ⟨σ, a, ha, hordA⟩ := exists_cyclotomicChar_ordRat_jacobi_eq hJ hB hx A hAp
  rw [hordA] at hbase
  exact ⟨a, by exact_mod_cast hbase.symm⟩

/-- At a place where `p` is a unit, the rational-cyclotomic Jacobi unit has
valuation one. -/
lemma valuation_jacobiRationalCyclotomicUnit_eq_one
    (hJ : IsJacobiFamily p B c M J) {x : QZ} (hx : M • x = 0)
    {A : ClosurePlace} {w : FinPlace (rationalCyclotomicField M)}
    (hAw : IsPlaceOver A w) (hpA : A.valuation (p : Ω) = 1) :
    w.valuation (rationalCyclotomicField M)
      (jacobiRationalCyclotomicUnit hJ hx : rationalCyclotomicField M) = 1 := by
  rw [← hAw.valuationVia_eq_one_iff]
  exact hJ.valuation_eq_one hx A hpA

end New.OddPart

#print axioms New.OddPart.jacobi_mem_rationalCyclotomicField
#print axioms New.OddPart.jacobiRationalCyclotomicUnit
#print axioms New.OddPart.norm_jacobiRationalCyclotomicUnit
#print axioms New.OddPart.decompGroup_le_cyclotomicKer_of_modEq_one
#print axioms New.OddPart.neg_log_valuation_jacobiRationalCyclotomicUnit
#print axioms New.OddPart.valuation_jacobiRationalCyclotomicUnit_eq_one
