import ClassicalRationalCyclotomic

/-!
# The one-prime orbit smoothing of a classical Jacobi unit

For a Jacobi family at level `q * M`, the product over the full `q`-torsion
orbit of `J x / J (x + b)` descends to `Q(μ_M)`.  Its orders are obtained from
`sum_floorDiff`, and its factors are principal units at every place above `q`.
No distribution-relation root of unity is used.
-/

noncomputable section

namespace New.OddPart

open Int Finset NumberField IntermediateField AddChar MulChar AddMonoidHom QZ ZMod
  QuotientAddGroup HasEnoughRootsOfUnity Embeddings ComplexEmbedding ValuationSubring
  Cohomology NeZero Fact Ideal

open scoped BigOperators

variable {p c M q : ℕ} [hp : Fact p.Prime] [NeZero M] [NeZero q]
  {B : ClosurePlace} {J : QZ → DiscreteUnits Ω}

/-- The full `q`-torsion orbit quotient, written additively on `Ωˣ`.
Multiplicatively this is `∏ b, J x / J (x + b / q)`. -/
def smoothedJacobi (q : ℕ) [NeZero q] (J : QZ → DiscreteUnits Ω) (x : QZ) :
    DiscreteUnits Ω :=
  ∑ b : ZMod q, (J x - J (x + ofZMod q b))

lemma nsmul_ofZMod_self (q : ℕ) [NeZero q] (b : ZMod q) :
    q • ofZMod q b = 0 := by
  have hbz : q • b = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [← map_nsmul, hbz, map_zero]

lemma smoothedJacobi_torsion_add_level {x : QZ} (hx : M • x = 0)
    (b : ZMod q) : (q * M) • (x + ofZMod q b) = 0 := by
  have hb := nsmul_ofZMod_self q b
  rw [smul_add, mul_smul, mul_smul, hx, smul_zero,
    smul_comm q M (ofZMod q b), hb, smul_zero, add_zero]

lemma smoothedJacobi_mem_principalUnits
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0)
    [Fact q.Prime] (A : ClosurePlace) (hq : q ∣ p - 1) (hA : A.valuation (q : Ω) < 1) :
    smoothedJacobi q J x ∈ principalUnits A := by
  have hx' : (q * M) • x = 0 := by simp [mul_smul, hx]
  apply _root_.sum_mem
  intro b _
  exact neg_mem (hJ.sub_mem_principalUnits hx' q A (ofZMod q b)
    (nsmul_ofZMod_self q b) hq hA)

lemma toMul_smoothedJacobi (x : QZ) :
    (smoothedJacobi q J x).toMul.val =
      ∏ b : ZMod q, ((J x).toMul.val / (J (x + ofZMod q b)).toMul.val) := by
  simp [smoothedJacobi, toMul_sub, toMul_sum]

lemma ordRat_smoothedJacobi
    (hJ : IsJacobiFamily p B c (q * M) J) (hc : c.Coprime q) {x : QZ} (hx : M • x = 0) :
    ordRat ℚ B (smoothedJacobi q J x) =
      ((q * floorDiff c x - floorDiff c (q • x) : ℤ) : ℚ) := by
  have hx' : (q * M) • x = 0 := by simp [mul_smul, hx]
  rw [smoothedJacobi, map_sum]
  have hterm (b : ZMod q) :
      ordRat ℚ B (J x - J (x + ofZMod q b)) =
        ((floorDiff c x - floorDiff c (x + ofZMod q b) : ℤ) : ℚ) := by
    rw [map_sub, hJ.ordRat_eq hx',
      hJ.ordRat_eq (smoothedJacobi_torsion_add_level hx b)]
    norm_num
  simp_rw [hterm]
  rw [← Int.cast_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hs := sum_floorDiff hc x (v := (1 : ZMod q)) (by simp)
  simp only [one_mul] at hs
  rw [hs]

/-- An automorphism acts on the full orbit quotient by the corresponding
translate of its base point. -/
lemma galUnitsRep_smoothedJacobi_eq
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0)
    (σ : Gal(Ω/ℚ)) (a : ℕ)
    (ha : (cyclotomicCharMod Ω (q * M) σ : ZMod (q * M)) = (a : ZMod (q * M))) :
    galUnitsRep σ (smoothedJacobi q J x) = smoothedJacobi q J (a • x) := by
  have hqM : q ∣ q * M := ⟨M, rfl⟩
  let v : (ZMod q)ˣ := Units.map
    (ZMod.castHom hqM (ZMod q)).toMonoidHom (cyclotomicCharMod Ω (q * M) σ)
  have hav : (v : ZMod q) = (a : ZMod q) := by
    change (ZMod.castHom hqM (ZMod q))
      (cyclotomicCharMod Ω (q * M) σ : ZMod (q * M)) = (a : ZMod q)
    rw [ha]
    simp
  have hv (b : ZMod q) :
      a • ofZMod q b = ofZMod q ((v : ZMod q) * b) := by
    rw [← map_nsmul, nsmul_eq_mul, hav]
  have hx' : (q * M) • x = 0 := by simp [mul_smul, hx]
  calc
    galUnitsRep σ (smoothedJacobi q J x) =
        ∑ b : ZMod q, (J (a • x) - J (a • (x + ofZMod q b))) := by
      simp only [smoothedJacobi, map_sum, map_sub]
      apply sum_congr rfl
      intro b _
      rw [hJ.galUnitsRep_apply hx' σ a ha,
        hJ.galUnitsRep_apply (smoothedJacobi_torsion_add_level hx b) σ a ha]
    _ = ∑ b : ZMod q, (J (a • x) - J (a • x + ofZMod q ((v : ZMod q) * b))) := by
      apply sum_congr rfl
      intro b _
      rw [smul_add, hv]
    _ = smoothedJacobi q J (a • x) := by
      let e₀ : AddAut (ZMod q) := AddAut.mulLeft v
      let e : ZMod q ≃ ZMod q := e₀.toEquiv
      exact e.sum_comp (fun b ↦ J (a • x) - J (a • x + ofZMod q b))

/-- The full orbit quotient is invariant under an automorphism fixing the
`M`-th roots of unity. -/
lemma galUnitsRep_smoothedJacobi
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0)
    (σ : Gal(Ω/ℚ)) (hσ : cyclotomicCharMod Ω M σ = 1) :
    galUnitsRep σ (smoothedJacobi q J x) = smoothedJacobi q J x := by
  let a : ℕ := (cyclotomicCharMod Ω (q * M) σ : ZMod (q * M)).val
  have ha : (cyclotomicCharMod Ω (q * M) σ : ZMod (q * M)) = (a : ZMod (q * M)) :=
    (ZMod.natCast_zmod_val _).symm
  have hMN : M ∣ q * M := ⟨q, by ac_rfl⟩
  have haM : (cyclotomicCharMod Ω M σ : ZMod M) = (a : ZMod M) :=
    cyclotomicCharMod_eq_of_dvd hMN ha
  have hax : a • x = x := by
    obtain ⟨y, rfl⟩ := exists_ofZMod hx
    have hcast : (a : ZMod M) = 1 := by
      rw [← haM]
      simpa using congrArg (fun u : (ZMod M)ˣ ↦ (u : ZMod M)) hσ
    simp [← map_nsmul, nsmul_eq_mul, hcast]
  rw [galUnitsRep_smoothedJacobi_eq hJ hx σ a ha, hax]

lemma smoothedJacobi_mem_rationalCyclotomicField
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0) :
    (smoothedJacobi q J x).toMul.val ∈ rationalCyclotomicField M := by
  change ∀ σ : (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker,
    σ • (smoothedJacobi q J x).toMul.val = (smoothedJacobi q J x).toMul.val
  intro σ
  exact congrArg (fun y : DiscreteUnits Ω ↦ y.toMul.val)
    (galUnitsRep_smoothedJacobi hJ hx σ.1 σ.2)

/-- The orbit-smoothed Jacobi value as a genuine unit of `Q(μ_M)`. -/
noncomputable def smoothedJacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0) :
    (rationalCyclotomicField M)ˣ :=
  Units.mk0 ⟨(smoothedJacobi q J x).toMul.val,
    smoothedJacobi_mem_rationalCyclotomicField hJ hx⟩ (by
      intro hzero
      exact (smoothedJacobi q J x).toMul.ne_zero (congrArg Subtype.val hzero))

@[simp] lemma coe_smoothedJacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0) :
    (((smoothedJacobiRationalCyclotomicUnit hJ hx : rationalCyclotomicField M) :
      rationalCyclotomicField M) : Ω) = (smoothedJacobi q J x).toMul.val := rfl

lemma ofBase_smoothedJacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0) :
    DiscreteUnits.ofBase (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker Ω
      (.ofMul (smoothedJacobiRationalCyclotomicUnit hJ hx)) = smoothedJacobi q J x := by
  ext
  rfl

lemma norm_smoothedJacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0)
    (φ : rationalCyclotomicField M →+* ℂ) :
    ‖φ (smoothedJacobiRationalCyclotomicUnit hJ hx : rationalCyclotomicField M)‖ = 1 := by
  have hx' : (q * M) • x = 0 := by simp [mul_smul, hx]
  rw [← lift_algebraMap_apply Ω φ]
  simp [toMul_smoothedJacobi, hJ.norm_eq_one hx',
    hJ.norm_eq_one (smoothedJacobi_torsion_add_level hx _)]

lemma valuation_smoothedJacobiRationalCyclotomicUnit_eq_one
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0)
    {A : ClosurePlace} {w : FinPlace (rationalCyclotomicField M)}
    (hAw : IsPlaceOver A w) (hpA : A.valuation (p : Ω) = 1) :
    w.valuation (rationalCyclotomicField M)
      (smoothedJacobiRationalCyclotomicUnit hJ hx : rationalCyclotomicField M) = 1 := by
  have hx' : (q * M) • x = 0 := by simp [mul_smul, hx]
  rw [← hAw.valuationVia_eq_one_iff]
  change A.valuation (smoothedJacobi q J x).toMul.val = 1
  simp [toMul_smoothedJacobi, hJ.valuation_eq_one hx', hpA,
    hJ.valuation_eq_one (smoothedJacobi_torsion_add_level hx _)]

/-- The literal local `T`-congruence for the descended unit at every finite place
above the smoothing prime `q`. -/
lemma valuation_smoothedJacobiRationalCyclotomicUnit_sub_one_lt_one
    (hJ : IsJacobiFamily p B c (q * M) J) {x : QZ} (hx : M • x = 0)
    [Fact q.Prime] {A : ClosurePlace} {w : FinPlace (rationalCyclotomicField M)}
    (hAw : IsPlaceOver A w) (hq : q ∣ p - 1) (hA : A.valuation (q : Ω) < 1) :
    w.valuation (rationalCyclotomicField M)
      ((smoothedJacobiRationalCyclotomicUnit hJ hx : rationalCyclotomicField M) - 1) < 1 := by
  apply hAw.isEquiv.lt_one_iff_lt_one.mp
  change A.valuation ((smoothedJacobi q J x).toMul.val - 1) < 1
  exact smoothedJacobi_mem_principalUnits hJ hx A hq hA

/-- The smoothed order formula at every closure place above the completely split
rational prime, with one shared translate for the entire orbit. -/
lemma exists_cyclotomicChar_ordRat_smoothedJacobi_eq
    (hJ : IsJacobiFamily p B c (q * M) J) (hB : B.valuation (p : Ω) < 1)
    (hc : c.Coprime q) {x : QZ} (hx : M • x = 0) (A : ClosurePlace)
    (hA : A.valuation (p : Ω) < 1) :
    ∃ (σ : Gal(Ω/ℚ)) (a : ℕ),
      (cyclotomicCharMod Ω (q * M) σ : ZMod (q * M)) = (a : ZMod (q * M)) ∧
      ordRat ℚ A (smoothedJacobi q J x) =
        ((q * floorDiff c (a • x) - floorDiff c (q • (a • x)) : ℤ) : ℚ) := by
  obtain ⟨v, -, -, over_p⟩ := exists_rat_place_of_prime hp.out
  obtain ⟨σ, hσ⟩ := (over_p A hA).exists_smul Gal(Ω/ℚ) (over_p B hB)
  let a : ℕ := (cyclotomicCharMod Ω (q * M) σ : ZMod (q * M)).val
  have ha : (cyclotomicCharMod Ω (q * M) σ : ZMod (q * M)) = (a : ZMod (q * M)) :=
    (ZMod.natCast_zmod_val _).symm
  refine ⟨σ, a, ha, ?_⟩
  have hax : M • (a • x) = 0 := by rw [smul_comm, hx, smul_zero]
  rw [← (over_p A hA).ordRat_smul σ, hσ,
    galUnitsRep_smoothedJacobi_eq hJ hx σ a ha,
    ordRat_smoothedJacobi hJ hc hax]

/-- Normalized orders of the descended smoothed unit at every place above the
completely split selected prime. -/
lemma neg_log_valuation_smoothedJacobiRationalCyclotomicUnit
    (hJ : IsJacobiFamily p B c (q * M) J) (hB : B.valuation (p : Ω) < 1)
    (hc : c.Coprime q) {x : QZ} (hx : M • x = 0)
    {A : ClosurePlace} {w : FinPlace (rationalCyclotomicField M)}
    (hA : IsPlaceOver A (ratPlace hp.out)) (hAw : IsPlaceOver A w)
    (hpM : p ≡ 1 [MOD M]) (hMA : A.valuation (M : Ω) = 1) :
    ∃ a : ℕ, -((w.valuation (rationalCyclotomicField M)
      (smoothedJacobiRationalCyclotomicUnit hJ hx : rationalCyclotomicField M)).log : ℤ) =
      q * floorDiff c (a • x) - floorDiff c (q • (a • x)) := by
  have hdecomp := decompGroup_le_cyclotomicKer_of_modEq_one hA hpM hMA
  have hord : ordRat (rationalCyclotomicField M) A = ordRat ℚ A := by
    simpa only [rationalCyclotomicField] using
      ((hA.ramification_in_tower (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker hAw).1
        hdecomp).2
  have hbase := hAw.ordRat_ofBase
    (Γ := (cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω M).ker)
    (smoothedJacobiRationalCyclotomicUnit hJ hx)
  rw [ofBase_smoothedJacobiRationalCyclotomicUnit, hord] at hbase
  have hAp : A.valuation (p : Ω) < 1 := by
    simpa [q_ratPlace] using hA.valuation_q_lt_one
  obtain ⟨σ, a, ha, hordA⟩ :=
    exists_cyclotomicChar_ordRat_smoothedJacobi_eq hJ hB hc hx A hAp
  rw [hordA] at hbase
  exact ⟨a, by exact_mod_cast hbase.symm⟩

end New.OddPart

#print axioms New.OddPart.smoothedJacobi
#print axioms New.OddPart.nsmul_ofZMod_self
#print axioms New.OddPart.smoothedJacobi_torsion_add_level
#print axioms New.OddPart.smoothedJacobi_mem_principalUnits
#print axioms New.OddPart.toMul_smoothedJacobi
#print axioms New.OddPart.ordRat_smoothedJacobi
#print axioms New.OddPart.galUnitsRep_smoothedJacobi_eq
#print axioms New.OddPart.galUnitsRep_smoothedJacobi
#print axioms New.OddPart.smoothedJacobi_mem_rationalCyclotomicField
#print axioms New.OddPart.smoothedJacobiRationalCyclotomicUnit
#print axioms New.OddPart.coe_smoothedJacobiRationalCyclotomicUnit
#print axioms New.OddPart.ofBase_smoothedJacobiRationalCyclotomicUnit
#print axioms New.OddPart.norm_smoothedJacobiRationalCyclotomicUnit
#print axioms New.OddPart.valuation_smoothedJacobiRationalCyclotomicUnit_eq_one
#print axioms New.OddPart.valuation_smoothedJacobiRationalCyclotomicUnit_sub_one_lt_one
#print axioms New.OddPart.exists_cyclotomicChar_ordRat_smoothedJacobi_eq
#print axioms New.OddPart.neg_log_valuation_smoothedJacobiRationalCyclotomicUnit
