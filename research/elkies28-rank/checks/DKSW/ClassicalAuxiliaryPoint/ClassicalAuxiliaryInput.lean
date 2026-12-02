import ClassicalAuxiliaryPoint
import New.Congruences.FirstOrder.CyclicLayerRibetIndex

/-!
# The classical-attachment auxiliary route on the actual layer cone

The only global Galois representations supplied here are the standard ordinary
Hida--Wiles attachments at the auxiliary classical points. Their good Frobenius
and local filtration clauses are converted to `AuxiliaryHilbertPoint` by the
arithmetic constructor in `ClassicalAuxiliaryPoint`. The existing interpolation
and determinant arguments then apply without a target representation or a
second set of auxiliary ordinary flags.
-/

noncomputable section

namespace ERH.DKRibet

open New NumberField Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
  {p : ℕ} [Fact p.Prime] {n : Ideal (𝓞 F)} {hn : n ≠ 0}

local notation "K" => PadicAlgCl p
local notation "Cl" => RayIdealClass F n hn

/-- Compact Hecke data together with the standard ordinary representation at
all auxiliary points. Unlike `AuxiliaryHilbertPoint`, this structure does not
separately postulate good Frobenius polynomials or ordinary filtrations: those
are proved from `representations`. -/
structure ClassicalAuxiliaryPoint (η : Cl →* K) (a : Ideal (𝓞 F) → K)
    (k : ℕ) (bad : Finset (FinPlace F)) where
  Coeff : Type
  Aux : Type
  [ring : CommRing Coeff]
  [topology : TopologicalSpace Coeff]
  [compact : CompactSpace Coeff]
  point : Option Aux → Coeff →+* K
  continuous_point : ∀ i, Continuous (point i)
  separates : Function.Injective fun x : Coeff ↦ fun i : Aux ↦ point (some i) x
  traceCoeff : FinPlace F → Coeff
  detCoeff : FinPlace F → Coeff
  eigen : ∀ v, point none (traceCoeff v) = a v.asIdeal
  constant : ∀ v ∉ bad, ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p →
    point none (detCoeff v) = rayWeight η v.asIdeal * (v.q : K) ^ (k-1)
  nebentype : Aux → Cl →* K
  detGood : ∀ i v, v ∉ bad → point (some i) (detCoeff v) =
    rayWeight (nebentype i) v.asIdeal * (v.q : K) ^ (k-1)
  rho : Aux → Gal(Ω/F) →* GL (Fin 2) K
  representations : ∀ i, IsOrdinaryHilbertRepresentation F p k bad
    (hilbertRayAvatar (nebentype i)) (fun v ↦ point (some i) (traceCoeff v)) (rho i)
  conjugation : Gal(Ω/F)
  square_one : conjugation * conjugation = 1
  odd : ∀ i, (rho i conjugation).val.det = -1

attribute [instance] ClassicalAuxiliaryPoint.ring ClassicalAuxiliaryPoint.topology
  ClassicalAuxiliaryPoint.compact

/-- The arithmetic comparison with Artin and cyclotomic Frobenius values turns
classical ordinary attachments into the exact target-free auxiliary package. -/
def ClassicalAuxiliaryPoint.toAuxiliary
    {η : Cl →* K} {a : Ideal (𝓞 F) → K} {k : ℕ} {bad : Finset (FinPlace F)}
    (S : ClassicalAuxiliaryPoint (F := F) (p := p) (n := n) (hn := hn) η a k bad)
    (hb : CoversHilbertLevel n p bad) :
    AuxiliaryHilbertPoint (F := F) (p := p) (n := n) (hn := hn) η a k bad :=
  auxiliaryHilbertPoint_of_classical η a k bad hb S.point S.continuous_point S.separates
    S.traceCoeff S.detCoeff S.eigen S.constant S.nebentype S.detGood S.rho
    S.representations S.conjugation S.square_one S.odd

variable (F p) in
/-- At every localized target point, compact Hecke data and standard ordinary
classical representations at all auxiliary weights. -/
def StabilizedClassicalInput : Type 1 :=
  ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0} {k : ℕ} (_ : 2 < k) {ι : K →+* ℂ}
    {η χ : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K} (_ : localizedPoint ι p k η χ a)
    (bad : Finset (FinPlace F)) (_ : CoversHilbertLevel n p bad),
      ClassicalAuxiliaryPoint (F := F) (p := p) (n := n) (hn := hn) η a k bad

/-- The target-free auxiliary package used by the R27 Ribet route. -/
theorem StabilizedClassicalInput.auxiliary (G : StabilizedClassicalInput F p) :
    StabilizedAuxiliaryInput F p := by
  intro n hn k hk ι η χ a h bad hb
  exact ⟨(G hk h bad hb).toAuxiliary hb⟩

/-- Ordinary localized attachment without separately assuming auxiliary
Frobenius polynomials or auxiliary local flags. -/
theorem LocalizedAttachmentInput.of_classical (G : StabilizedClassicalInput F p) :
    LocalizedAttachmentInput F p :=
  StabilizedAuxiliaryInput.attachment (F := F) (p := p)
    (StabilizedClassicalInput.auxiliary G)

#print axioms ClassicalAuxiliaryPoint.toAuxiliary
#print axioms StabilizedClassicalInput.auxiliary
#print axioms LocalizedAttachmentInput.of_classical

end ERH.DKRibet

namespace New.OddPart.SelmerLayer.LayerRibetDatum

open New NumberField Polynomial New.BrumerStark ERH.DKRibet
open New.OddPart New.OddPart.SelmerLayer New.OddPart.RitterWeiss LinearMap Matrix _root_.Module
open scoped TensorProduct MonoidAlgebra New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω]
  (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)

/-- On the actual cyclic cone, classical ordinary attachments on the auxiliary
weights suffice for the determinant/Stickelberger ideal equality. -/
theorem ideal_eq_of_cone_cusps_classical (A : D.ConeArithmetic M)
    (cusps : D.tameCusps M A.embedding A.rayLevel)
    (G : StabilizedClassicalInput (maximalRealSubfield E) p) :
    Ideal.span {M.matrix.det} = Ideal.span {M.theta} := by
  apply (D.integralIndexOfCone M A).ideal_eq_of_attachment _
    (StabilizedAuxiliaryInput.attachment (StabilizedClassicalInput.auxiliary G))
  exact (D.integralIndexOfCone_cusp M A).2 cusps

/-- Consequently the original signed Stickelberger polynomial belongs to the
Fitting sup ideal of the actual layer Selmer module, including at `p = 2`.
The analytic cone, Hecke comparison and cofinal cusp inputs remain explicit. -/
theorem polynomial_mem_fitt_of_classical (A : D.ConeArithmetic M)
    (cusps : D.tameCusps M A.embedding A.rayLevel)
    (G : StabilizedClassicalInput (maximalRealSubfield E) p) :
    D.polynomial ∈ New.Selmer.fitt ℤ_[p][X] D.selmer ⊔
      Ideal.span {(X ^ D.order - 1 : ℤ_[p][X])} := by
  exact M.mem_fitt D.polynomial D.eval_polynomial
    (D.ideal_eq_of_cone_cusps_classical M A cusps G)

#print axioms ideal_eq_of_cone_cusps_classical
#print axioms polynomial_mem_fitt_of_classical

end New.OddPart.SelmerLayer.LayerRibetDatum
