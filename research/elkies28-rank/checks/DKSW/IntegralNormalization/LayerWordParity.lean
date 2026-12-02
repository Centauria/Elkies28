import New.Congruences.FirstOrder.DyadicEvenVanishing
import New.Congruences.FirstOrder.DyadicWordNonvanishing

/-!
# Raw inverse-class Stickelberger words are anti-invariant

The analytic trivial-zero theorem gives `θ(g*c) = -θ(g)`.  We turn that pointwise
parity into the exact integral group-ring identity `(1+c) * inverseClassTheta = 0`.
This is the premise needed when an integral normalized class is extracted from
its dyadic-minus quotient representative.
-/

noncomputable section

open scoped MonoidAlgebra BigOperators

namespace DKSW.Adversarial

/-- Coefficients of `(1+[c])` times a finite group-ring word. -/
theorem coeff_one_add_of_mul_sum_smul {G : Type} [CommGroup G] [Fintype G]
    (c : G) (hc : c * c = 1) (a : G → ℤ) (t : G) :
    (((1 + MonoidAlgebra.of ℤ G c) * ∑ s : G, a s • MonoidAlgebra.of ℤ G s).coeff t) =
      a t + a (c * t) := by
  classical
  simp only [add_mul, one_mul, map_add, MonoidAlgebra.coeff_add, Finset.mul_sum,
    MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_single]
  have h₁ : (∑ x : G, if x = t then a x else 0) = a t := by simp
  have h₂ : (∑ x : G, if c * x = t then a x else 0) = a (c * t) := by
    rw [Finset.sum_eq_single (c * t)]
    · have hct : c * (c * t) = t := by rw [← mul_assoc, hc, one_mul]
      simp [hct]
    · intro b _ hb
      have hne : c * b ≠ t := by
        intro heq
        apply hb
        calc
          b = c * (c * b) := by rw [← mul_assoc, hc, one_mul]
          _ = c * t := by rw [heq]
      simp [hne]
    · simp
  change (Finsupp.applyAddHom (M := ℤ) t) (∑ i : G,
    ((MonoidAlgebra.single i (a i)).coeff +
      (MonoidAlgebra.single (c * i) (a i)).coeff)) = _
  rw [map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_add_distrib, h₁, h₂]

/-- An inverse-class word with `a(c*s) = -a(s)` is killed by `1+c`. -/
theorem one_add_of_mul_sum_smul_eq_zero_of_anti {G : Type} [CommGroup G] [Fintype G]
    (c : G) (hc : c * c = 1) (a : G → ℤ) (ha : ∀ s, a (c * s) = -a s) :
    (1 + MonoidAlgebra.of ℤ G c) * ∑ s : G, a s • MonoidAlgebra.of ℤ G s = 0 := by
  ext t
  rw [coeff_one_add_of_mul_sum_smul c hc a t, ha, add_neg_cancel]
  rfl

end DKSW.Adversarial


open NumberField New New.BrumerStark New.OddPart New.OddPart.SelmerLayer New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate New.OddPart.DyadicWordNonvanishing

namespace DKSW.Adversarial

section ActualLayer

private local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable (b : ℕ)

local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "GAL" => RibetLayerGroup 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local notation "c" => layerConjugation 2 E b
local notation "cq" => layerPlusConj 2 E b
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

attribute [local instance] layerBaseAlgebra ribetLayerCommGroup

private local instance : Finite Q :=
  (layerPlusSubgroup 2 E b).toSubgroup.quotient_finite_of_isOpen
    (layerPlusSubgroup 2 E b).isOpen'
private local instance : Fintype Q := Fintype.ofFinite _

/-- The abstract layer quotient is abelian, via its injective label map. -/
private local instance : CommGroup Q :=
  { (inferInstance : Group Q) with
    mul_comm := fun x y => layerPlusEmb_injective b (by rw [map_mul, mul_comm, map_mul]) }

/-- The original smoothed Dirichlet coefficients give exact integral
anti-invariance of the raw inverse-class word, not merely a quotient identity. -/
theorem one_add_conj_mul_inverseClassTheta_eq_zero
    {η : Ideal (𝓞 F) →* ℤ} (hη : IsRelSymbol 2 E η)
    (S : Finset (FinPlace F)) (hS : ∀ v : FinPlace F, v ∈ S ↔ η v.asIdeal = 0)
    {q : FinPlace F} {q₀ : labels}
    (hq₁ : (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)))
    (hq₂ : (q₀.2 : ℤ) = η q.asIdeal)
    {zvalues : labels → ℂ}
    (hz : ∀ t, IsDirichletValue (classCoeff 2 η b t) 0 (zvalues t))
    {θ : labels → ℤ}
    (hθ : ∀ t, (θ t : ℂ) = zvalues t - (q.q : ℂ) * zvalues (t * q₀⁻¹)) :
    (1 + MonoidAlgebra.of ℤ GAL c) * inverseClassTheta (E := E) b θ = 0 := by
  rw [inverseClassTheta_eq_sum_galois]
  apply one_add_of_mul_sum_smul_eq_zero_of_anti c (layerConj_sq b)
  intro s
  obtain ⟨t, rfl⟩ := (layerQuotientRestriction_bijective (E := E) b).surjective s
  have hct : c * layerQuotientRestriction 2 E b t =
      layerQuotientRestriction 2 E b (t * cq) := by
    rw [map_mul, layerQuotientRestriction_conj, mul_comm]
  rw [hct, layerLabelEquiv_layerQuotientRestriction,
    layerLabelEquiv_layerQuotientRestriction]
  have hinv : (t * cq)⁻¹ = t⁻¹ * cq := by
    calc
      (t * cq)⁻¹ = cq * t⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (layerPlusConj_mul_self b)]
      _ = t⁻¹ * cq := mul_comm _ _
  simpa only [← map_inv, hinv] using
    (New.OddPart.DyadicEvenVanishing.smoothed_conj_eq_neg hη b S hS hq₁ hq₂ hz hθ t⁻¹)

#print axioms DKSW.Adversarial.coeff_one_add_of_mul_sum_smul
#print axioms DKSW.Adversarial.one_add_of_mul_sum_smul_eq_zero_of_anti
#print axioms DKSW.Adversarial.one_add_conj_mul_inverseClassTheta_eq_zero

end ActualLayer

end DKSW.Adversarial
