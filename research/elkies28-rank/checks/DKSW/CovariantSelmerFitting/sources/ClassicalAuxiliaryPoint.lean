import New.Congruences.BrumerStark.AuxiliaryHilbertAttachment

/-!
# Auxiliary Hilbert points from classical ordinary attachments

A standard Hida--Wiles ordinary representation at each auxiliary classical
point already contains the good Frobenius trace/determinant and the ordinary
local filtration. This file packages exactly those standard representations
as the target-free auxiliary package used by the Ribet determinant route.
The compact Hecke evaluations and their ray-character compatibility are kept
explicit; no target representation is supplied.
-/

noncomputable section

namespace ERH.DKRibet

open New NumberField Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient

variable {F Coeff Aux : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
  {p : ℕ} [Fact p.Prime] {n : Ideal (𝓞 F)} {hn : n ≠ 0}
  [CommRing Coeff] [TopologicalSpace Coeff] [CompactSpace Coeff]

local notation "K" => PadicAlgCl p
local notation "Cl" => RayIdealClass F n hn

omit [IsTotallyReal F] in
/-- At a good arithmetic Frobenius, the trace and determinant clauses of a
standard ordinary Hilbert representation give its Hecke characteristic
polynomial. Artin reciprocity evaluates the diamond character, while the
cyclotomic character evaluates to the residue cardinality. -/
theorem charpoly_at_frobenius_of_classical
    {k : ℕ} {bad : Finset (FinPlace F)} (hb : CoversHilbertLevel n p bad)
    {θ : Cl →* K} {a : FinPlace F → K} {ρ : Gal(Ω/F) →* GL (Fin 2) K}
    (hρ : IsOrdinaryHilbertRepresentation F p k bad (hilbertRayAvatar θ) a ρ)
    {v : FinPlace F} (hv : v ∉ bad) (A : ClosurePlace) (hA : IsPlaceOver A v)
    {g : Gal(Ω/F)} (hg : IsFrob A v.q g) {d : K}
    (hd : d = rayWeight θ v.asIdeal * (v.q : K) ^ (k-1)) :
    (ρ g).val.charpoly = X ^ 2 - C (a v) * X + C d := by
  classical
  let _ : ThePrime p := ⟨⟩
  have hp : ¬p ∣ v.q := fun h ↦ (hb v hv).2 (finPlace_mem_above_of_dvd v h)
  have good := hρ.2.2.2.2.1 v hv hp A hA
  have hpO : (p : 𝓞 F) ∉ v.asIdeal := by
    intro h
    apply (hb v hv).2
    apply Multiset.mem_toFinset.mpr
    apply (Ideal.mem_normalizedFactors_iff (I := Ideal.span {(p : 𝓞 F)}) ?_).mpr
    · exact ⟨v.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr h⟩
    · exact mt Ideal.span_singleton_eq_bot.mp
        (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  have cyc : (cyclotomicCharIn K Ω p g : K) = v.q := by
    change algebraMap ℤ_[p] K ((cyclotomicChar Ω p g).val) = _
    rw [hg.cyclotomicChar_eq p (hA.valuation_natCast_eq_one_iff.mpr hpO), map_natCast]
  have ray : rayWeight θ v.asIdeal = (hilbertRayAvatar θ g : K) := by
    change ((rayIdealClass F n hn v.asIdeal).map θ).getD 0 = _
    rw [hilbertRayAvatar_at_frobenius θ (hb v hv).1 hA hg]
    rfl
  have trace : (ρ g).val.trace = a v := good.2 g hg
  have det := hρ.2.2.2.1 g
  change (ρ g).val.det = (hilbertRayAvatar θ g : K) *
    (cyclotomicCharIn K Ω p g : K) ^ (k-1) at det
  rw [cyc, ← ray] at det
  rw [Matrix.charpoly_fin_two, trace, det, hd]

/-- Build the target-free auxiliary Hilbert package from the standard
Hida--Wiles ordinary representation attached to every auxiliary classical
point. `detGood` is the usual diamond/constant-coefficient compatibility;
`odd` is the common oddness at complex conjugation. The good Frobenius and
ordinary-local clauses are proved from `IsOrdinaryHilbertRepresentation`,
not postulated again. -/
def auxiliaryHilbertPoint_of_classical
    (η : Cl →* K) (a : Ideal (𝓞 F) → K) (k : ℕ) (bad : Finset (FinPlace F))
    (hb : CoversHilbertLevel n p bad)
    (point : Option Aux → Coeff →+* K)
    (continuous_point : ∀ i, Continuous (point i))
    (separates : Function.Injective fun x : Coeff ↦ fun i : Aux ↦ point (some i) x)
    (traceCoeff detCoeff : FinPlace F → Coeff)
    (eigen : ∀ v, point none (traceCoeff v) = a v.asIdeal)
    (constant : ∀ v ∉ bad, ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p →
      point none (detCoeff v) = rayWeight η v.asIdeal * (v.q : K) ^ (k-1))
    (nebentype : Aux → Cl →* K)
    (detGood : ∀ i v, v ∉ bad → point (some i) (detCoeff v) =
      rayWeight (nebentype i) v.asIdeal * (v.q : K) ^ (k-1))
    (rho : Aux → Gal(Ω/F) →* GL (Fin 2) K)
    (classical : ∀ i, IsOrdinaryHilbertRepresentation F p k bad
      (hilbertRayAvatar (nebentype i)) (fun v ↦ point (some i) (traceCoeff v)) (rho i))
    (conjugation : Gal(Ω/F)) (square_one : conjugation * conjugation = 1)
    (odd : ∀ i, (rho i conjugation).val.det = -1) :
    AuxiliaryHilbertPoint (F := F) (p := p) (n := n) (hn := hn) η a k bad := by
  classical
  let _ : ThePrime p := ⟨⟩
  refine
    { Coeff := Coeff
      Aux := Aux
      point := point
      continuous_point := continuous_point
      separates := separates
      rho := rho
      continuous_rho := fun i ↦ (classical i).1
      conjugation := conjugation
      square_one := square_one
      odd := odd
      traceCoeff := traceCoeff
      detCoeff := detCoeff
      eigen := eigen
      constant := constant
      good := ?_
      ordinary := ?_ }
  · intro i v hv A hA
    have hp : ¬p ∣ v.q := fun h ↦ (hb v hv).2 (finPlace_mem_above_of_dvd v h)
    have good := (classical i).2.2.2.2.1 v hv hp A hA
    refine ⟨good.1, fun g hg ↦ ?_⟩
    exact charpoly_at_frobenius_of_classical hb (classical i) hv A hA hg (detGood i v hv)
  · intro v hp A hA i
    obtain ⟨δ, M, hδ, hunram, hfrob, htri⟩ :=
      (classical i).2.2.2.2.2 v hp A hA
    exact ⟨δ, M, hδ, hunram, hfrob, fun g ↦ ⟨(htri g).1, (htri g).2.2⟩⟩

#print axioms charpoly_at_frobenius_of_classical
#print axioms auxiliaryHilbertPoint_of_classical

end ERH.DKRibet
