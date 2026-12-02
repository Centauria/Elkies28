import New.Congruences.BrumerStark.CofinalRibetDeterminant

/-!
# Target-free auxiliary attachment on the Ribet/Fitting route

`StabilizedAuxiliaryInput.attachment` already interpolates the target Galois
representation from the auxiliary Frobenius polynomials. Consequently the
ordinary determinant and index routes do not need `StabilizedGlobalInput`,
`StabilizedOrdinaryInput`, or `StabilizedIrreducibilityInput` once the target-free
auxiliary package is available.
-/

noncomputable section

namespace ERH.DKRibet

open New NumberField Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
  {p : ℕ} [Fact p.Prime]

#check StabilizedAuxiliaryInput.attachment

variable {B R : Type} [CommRing B] [CommRing R] {s : ℕ}

/-- The cofinal determinant test needs only the auxiliary interpolation package. -/
theorem CofinalRibetTest.det_mem_of_auxiliary
    {proj : B →+* R} {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : CofinalRibetTest F p proj matrix θ) (cusp : test.CuspCongruence)
    (aux : StabilizedAuxiliaryInput F p) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem_of_attachment cusp aux.attachment

/-- The integral determinant/Stickelberger ideal equality likewise needs only
auxiliary representations and their local flags, not a supplied target
representation or a separate stabilized irreducibility proof. -/
theorem IntegralRibetIndex.ideal_eq_of_auxiliary
    {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : IntegralRibetIndex F p matrix θ) (cusp : test.CuspCongruence)
    (aux : StabilizedAuxiliaryInput F p) :
    Ideal.span {matrix.det} = Ideal.span {θ} :=
  test.ideal_eq_of_attachment cusp aux.attachment

/-- At a single weight the same source serves the ordinary determinant test. -/
theorem OrdinaryRibetTest.det_mem_of_auxiliary
    {weight d : ℕ} {level : Ideal (𝓞 F)} {hn : level ≠ 0}
    {ι : PadicAlgCl p →+* ℂ} {residual : RayIdealClass F level hn →* PadicAlgCl p}
    {characters : Set (RayIdealClass F level hn →* PadicAlgCl p)}
    {selected : (RayIdealClass F level hn →* PadicAlgCl p) ×
      (Ideal (𝓞 F) → PadicAlgCl p)} {proj : B →+* R}
    {matrix : Matrix (Fin s) (Fin s) B} {θ : B}
    (test : OrdinaryRibetTest F p weight d level hn ι residual characters selected proj matrix θ)
    (hk : 2 < weight) (hweight : (p^d).totient ∣ weight - 1)
    (aux : StabilizedAuxiliaryInput F p) :
    proj matrix.det ∈ Ideal.span {proj θ} :=
  test.det_mem_of_attachment hk hweight aux.attachment

#print axioms StabilizedAuxiliaryInput.attachment
#print axioms CofinalRibetTest.det_mem_of_auxiliary
#print axioms IntegralRibetIndex.ideal_eq_of_auxiliary
#print axioms OrdinaryRibetTest.det_mem_of_auxiliary

end ERH.DKRibet
end
