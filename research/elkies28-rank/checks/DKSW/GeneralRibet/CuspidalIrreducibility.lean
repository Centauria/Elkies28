import New.Congruences.BrumerStark.HilbertLocalizedCuspidal
import New.Congruences.BrumerStark.CofinalRibetDeterminant

/-!
# Cuspidality removes the separate irreducibility input

The target irreducibility clause of a `HilbertPointSystem` is proved by the
strict Hecke trace estimate of its localized cusp form, together with the inertial
root supplied by the auxiliary ordinary filtrations. It is not independent input.
-/

noncomputable section

namespace ERH.DKRibet

open New NumberField Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
  {p : ℕ} [Fact p.Prime] {n : Ideal (𝓞 F)} {hn : n ≠ 0} {k : ℕ}
  {ι : PadicAlgCl p →+* ℂ} {η χ : RayIdealClass F n hn →* PadicAlgCl p}
  {a : Ideal (𝓞 F) → PadicAlgCl p} {bad : Finset (FinPlace F)}

/-- The full ordinary attachment at the distinguished localized cusp point.
Auxiliary ordinary flags are used, but target irreducibility is an output. -/
theorem HilbertPointSystem.ordinary_of_localized_cusp
    (S : HilbertPointSystem (F := F) (p := p) (n := n) (hn := hn) η a k bad)
    (hk : 1 < k) (ht : localizedPoint ι p k η χ a)
    (hl : S.AuxiliaryOrdinary) :
    IsOrdinaryHilbertRepresentation F p k bad (hilbertRayAvatar η)
      (fun v ↦ a v.asIdeal) (S.rho none) ∧
    ∀ g : Gal(Ω/F), ‖(S.rho none g).val.trace -
      (1 + (hilbertRayAvatar χ g : PadicAlgCl p))‖ < 1 :=
  ordinary_representation_of_localized_cuspidal_point
    (F := F) (R := S.Coeff) (ι := S.Aux) (p := p) (k := k) (n := n) (hn := hn)
    hk S.point S.continuous_point S.separates S.rho S.continuous_rho
    S.conjugation S.square_one S.odd (fun i ↦ i.elim bad S.badAux)
    S.traceCoeff S.detCoeff S.good ht S.eigen S.constant hl

/-- The distinguished representation of a Hilbert point system is irreducible at
its actual localized cuspidal specialization. Only the auxiliary ordinary flags
are required; irreducibility of the target is the conclusion. -/
theorem HilbertPointSystem.targetIrreducible_of_localized_cusp
    (S : HilbertPointSystem (F := F) (p := p) (n := n) (hn := hn) η a k bad)
    (hk : 1 < k) (ht : localizedPoint ι p k η χ a)
    (hl : S.AuxiliaryOrdinary) : S.TargetIrreducible :=
  (S.ordinary_of_localized_cusp hk ht hl).1.2.2.1

/-- Every compact global Hilbert producer has the previously separate stabilized
irreducibility provision, by cuspidality at each distinguished specialization. -/
theorem stabilizedIrreducibilityInput_of_localized_cusp
    (G : StabilizedGlobalInput F p) : StabilizedIrreducibilityInput F p G := by
  intro n hn k hk ι η χ a ht bad hb _
  exact (G hk ht bad hb).targetIrreducible_of_localized_cusp (by omega) ht ‹_›

/-- The compact global and auxiliary-ordinary data already give the complete
localized attachment; a separate irreducibility package is unnecessary. -/
theorem LocalizedAttachmentInput.of_global_of_localized_cusp
    (G : StabilizedGlobalInput F p) (ord : StabilizedOrdinaryInput F p G) :
    LocalizedAttachmentInput F p := by
  intro n hn k hk ι η χ a ht bad hb
  let S := G hk ht bad hb
  have hl := ord hk ht bad hb
  exact ⟨S.rho none, (S.ordinary_of_localized_cusp (by omega) ht hl).1⟩

variable {B R : Type} [CommRing B] [CommRing R] {s : ℕ}

/-- The ordinary determinant test after eliminating the redundant independent
irreducibility input.  The global producer and auxiliary local flags suffice. -/
theorem OrdinaryRibetTest.det_mem_of_global_of_localized_cusp
    {weight d : ℕ} {level : Ideal (𝓞 F)} {hn : level ≠ 0}
    {ι : PadicAlgCl p →+* ℂ} {residual : RayIdealClass F level hn →* PadicAlgCl p}
    {characters : Set (RayIdealClass F level hn →* PadicAlgCl p)}
    {selected : (RayIdealClass F level hn →* PadicAlgCl p) ×
      (Ideal (𝓞 F) → PadicAlgCl p)} {proj : B →+* R}
    {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : OrdinaryRibetTest F p weight d level hn ι residual characters selected proj matrix θ)
    (hk : 2 < weight) (hweight : (p^d).totient ∣ weight - 1)
    (G : StabilizedGlobalInput F p) (ord : StabilizedOrdinaryInput F p G) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem hk hweight G ord (stabilizedIrreducibilityInput_of_localized_cusp G)

/-- The cofinal determinant theorem needs only the compact global family and
its auxiliary ordinary flags. -/
theorem CofinalRibetTest.det_mem_of_global_of_localized_cusp
    {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (cusp : test.CuspCongruence)
    (G : StabilizedGlobalInput F p) (ord : StabilizedOrdinaryInput F p G) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem_of_attachment cusp (LocalizedAttachmentInput.of_global_of_localized_cusp G ord)

/-- The integral determinant/Stickelberger ideal equality no longer consumes
an independent irreducibility provision. -/
theorem IntegralRibetIndex.ideal_eq_of_global_of_localized_cusp
    {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) (cusp : test.CuspCongruence)
    (G : StabilizedGlobalInput F p) (ord : StabilizedOrdinaryInput F p G) :
    Ideal.span {matrix.det} = Ideal.span {θ} :=
  test.ideal_eq_of_attachment cusp (LocalizedAttachmentInput.of_global_of_localized_cusp G ord)

#print axioms HilbertPointSystem.ordinary_of_localized_cusp
#print axioms HilbertPointSystem.targetIrreducible_of_localized_cusp
#print axioms stabilizedIrreducibilityInput_of_localized_cusp
#print axioms LocalizedAttachmentInput.of_global_of_localized_cusp
#print axioms OrdinaryRibetTest.det_mem_of_global_of_localized_cusp
#print axioms CofinalRibetTest.det_mem_of_global_of_localized_cusp
#print axioms IntegralRibetIndex.ideal_eq_of_global_of_localized_cusp

end ERH.DKRibet
end
