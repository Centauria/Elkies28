import K28ClassTwoTorsionCharacters
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# The fundamental-system unit square-class cover

Dirichlet's theorem supplies a basis modulo torsion of arbitrary rank.  When
all torsion units are `±1`, adding `-1` to the fundamental system therefore
covers all integral units modulo field squares.  No concrete pair of units is
asserted to be a fundamental system without a separate basis theorem.
-/

open NumberField
open scoped BigOperators

namespace Elkies28.K28UnitSquareCover

noncomputable section

open Elkies28.K28ClassTwoTorsionBridge
open Elkies28.K28ClassTwoTorsionCharacters

/-- An integer has a zero/one square-class representative. -/
lemma exists_binaryExponent_add_eq_two_mul (n : ℤ) :
    ∃ c : ZMod 2, ∃ k : ℤ,
      n + binaryExponent (fun _ : Unit => c) () = 2 * k := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨0, k, ?_⟩
    simp only [binaryExponent, ite_eq_left]
    rw [hk]
    ring
  · refine ⟨1, k + 1, ?_⟩
    norm_num [binaryExponent]
    rw [hk]
    ring

/-- The fundamental system together with the sign/torsion representative.
The `none` coordinate is `-1`; the other coordinates are the actual lifts of
`basisModTorsion` supplied by `NumberField.Units.fundSystem`. -/
noncomputable def signedFundSystem (K : Type*) [Field K] [NumberField K] :
    Option (Fin (Units.rank K)) → (𝓞 K)ˣ
  | none => -1
  | some i => Units.fundSystem K i

/-- Coefficients for `signedFundSystem`, written separately for the sign and
for each fundamental-system coordinate. -/
def signedCoefficients {K : Type*} [Field K] [NumberField K]
    (c₀ : ZMod 2) (c : Fin (Units.rank K) → ZMod 2) :
    Option (Fin (Units.rank K)) → ZMod 2
  | none => c₀
  | some i => c i

/-- Dirichlet's fundamental system and its torsion classification give a unit
square-class cover.  This theorem uses `exist_unique_eq_mul_prod` and hence
`basisModTorsion`; it does not assume an arbitrary supplied family is a basis. -/
theorem binaryUnitSquareCover_signedFundSystem (K : Type*) [Field K] [NumberField K]
    (htorsion : ∀ ζ : (𝓞 K)ˣ, ζ ∈ Units.torsion K → ζ = 1 ∨ ζ = -1) :
    binaryUnitSquareCover (R := 𝓞 K) (K := K) (signedFundSystem K) := by
  classical
  intro v
  obtain ⟨⟨⟨ζ, hζ⟩, f⟩, hf, _⟩ := Units.exist_unique_eq_mul_prod K v
  choose c k hk using fun i => exists_binaryExponent_add_eq_two_mul (f i)
  let c₀ : ZMod 2 := if ζ = 1 then 0 else 1
  let coefficients : Option (Fin (Units.rank K)) → ZMod 2 := signedCoefficients c₀ c
  have hk' (i : Fin (Units.rank K)) :
      f i + binaryExponent coefficients (some i) = 2 * k i := by
    simpa only [coefficients, signedCoefficients, binaryExponent] using hk i
  have hs : ζ * (-1 : (𝓞 K)ˣ) ^ binaryExponent coefficients none = 1 := by
    by_cases hζ1 : ζ = 1
    · simp [hζ1, c₀, coefficients, signedCoefficients, binaryExponent]
    · have hζneg : ζ = -1 := (htorsion ζ hζ).resolve_left hζ1
      simp [hζneg, c₀, coefficients, signedCoefficients, binaryExponent]
  have hprod : (∏ i, Units.fundSystem K i ^ f i) *
      (∏ i, Units.fundSystem K i ^ binaryExponent (fun j => coefficients (some j)) i) =
      (∏ i, Units.fundSystem K i ^ k i) ^ 2 := by
    calc
      _ = ∏ i, Units.fundSystem K i ^ (f i +
          binaryExponent (fun j => coefficients (some j)) i) := by
        simp only [Finset.prod_mul_distrib, zpow_add]
      _ = ∏ i, Units.fundSystem K i ^ (2 * k i) := by
        apply Finset.prod_congr rfl
        intro i hi
        change Units.fundSystem K i ^ (f i + binaryExponent coefficients (some i)) = _
        rw [hk']
      _ = ∏ i, (Units.fundSystem K i ^ k i) ^ 2 := by
        apply Finset.prod_congr rfl
        intro i hi
        group
      _ = _ := by rw [Finset.prod_pow]
  refine ⟨coefficients,
    fieldUnitOfAlgebraUnit (R := 𝓞 K) (K := K)
      (unitRepresentativeProduct (Units.fundSystem K) k), ?_⟩
  rw [← map_mul, ← map_pow]
  congr 1
  calc
    v * unitRepresentativeProduct (signedFundSystem K) (binaryExponent coefficients) =
        (ζ * ∏ i, Units.fundSystem K i ^ f i) *
          ((-1 : (𝓞 K)ˣ) ^ binaryExponent coefficients none *
            ∏ i, Units.fundSystem K i ^
              binaryExponent (fun j => coefficients (some j)) i) := by
      rw [hf]
      simp [unitRepresentativeProduct, signedFundSystem, binaryExponent]
    _ = (ζ * (-1 : (𝓞 K)ˣ) ^ binaryExponent coefficients none) *
        ((∏ i, Units.fundSystem K i ^ f i) *
          ∏ i, Units.fundSystem K i ^ binaryExponent (fun j => coefficients (some j)) i) := by
      ac_rfl
    _ = (∏ i, Units.fundSystem K i ^ k i) ^ 2 := by rw [hs, one_mul, hprod]

/-- In odd degree the required torsion condition is a Mathlib theorem. -/
theorem binaryUnitSquareCover_signedFundSystem_of_odd_finrank
    (K : Type*) [Field K] [NumberField K] (hodd : Odd (Module.finrank ℚ K)) :
    binaryUnitSquareCover (R := 𝓞 K) (K := K) (signedFundSystem K) :=
  binaryUnitSquareCover_signedFundSystem K fun ζ hζ =>
    Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd ⟨ζ, hζ⟩

/-- Two coordinates of the actual fundamental system under a rank-two
certificate. -/
noncomputable def rankTwoFundSystem (K : Type*) [Field K] [NumberField K]
    (hr : Units.rank K = 2) : Fin 2 → (𝓞 K)ˣ :=
  fun i => Units.fundSystem K (Fin.cast hr.symm i)

/-- The sign followed by the two rank-two fundamental units, in the order
`(-1, u₁, u₂)`. -/
noncomputable def rankTwoSignedFundSystem (K : Type*) [Field K] [NumberField K]
    (hr : Units.rank K = 2) : Fin 3 → (𝓞 K)ˣ :=
  ![-1, rankTwoFundSystem K hr 0, rankTwoFundSystem K hr 1]

/-- Three explicitly ordered binary coefficients, for the sign, first
fundamental coordinate, and second fundamental coordinate respectively. -/
def rankTwoCoefficients (e₀ e₁ e₂ : ZMod 2) : Fin 3 → ZMod 2 := ![e₀, e₁, e₂]

/-- The rank-two Dirichlet cover with explicit sign and two fundamental-system
coefficients.  The square class of any other integral unit is `1` by torsion,
and `-1` supplies the only remaining sign class. -/
theorem exists_rankTwo_square_cover (K : Type*) [Field K] [NumberField K]
    (hr : Units.rank K = 2)
    (htorsion : ∀ ζ : (𝓞 K)ˣ, ζ ∈ Units.torsion K → ζ = 1 ∨ ζ = -1)
    (v : (𝓞 K)ˣ) :
    ∃ e₀ e₁ e₂ : ZMod 2, ∃ z : Kˣ,
      fieldUnitOfAlgebraUnit (R := 𝓞 K) (K := K) v *
        fieldUnitOfAlgebraUnit (R := 𝓞 K) (K := K)
          (unitRepresentativeProduct (rankTwoSignedFundSystem K hr)
            (binaryExponent (rankTwoCoefficients e₀ e₁ e₂))) = z ^ 2 := by
  classical
  obtain ⟨c, z, hz⟩ := (binaryUnitSquareCover_signedFundSystem K htorsion) v
  let e₀ := c none
  let e₁ := c (some (Fin.cast hr.symm 0))
  let e₂ := c (some (Fin.cast hr.symm 1))
  refine ⟨e₀, e₁, e₂, z, ?_⟩
  have hprod_fin : (∏ i, Units.fundSystem K i ^ binaryExponent c (some i)) =
      Units.fundSystem K (Fin.cast hr.symm 0) ^
          binaryExponent c (some (Fin.cast hr.symm 0)) *
        Units.fundSystem K (Fin.cast hr.symm 1) ^
          binaryExponent c (some (Fin.cast hr.symm 1)) := by
    calc
      _ = ∏ i : Fin 2, Units.fundSystem K (Fin.cast hr.symm i) ^
          binaryExponent c (some (Fin.cast hr.symm i)) := by
        symm
        apply Fintype.prod_equiv (finCongr hr.symm)
          (fun i : Fin 2 => Units.fundSystem K (Fin.cast hr.symm i) ^
            binaryExponent c (some (Fin.cast hr.symm i)))
          (fun i : Fin (Units.rank K) =>
            Units.fundSystem K i ^ binaryExponent c (some i))
        intro i
        rfl
      _ = _ := Fin.prod_univ_two _
  have hu : unitRepresentativeProduct (rankTwoSignedFundSystem K hr)
      (binaryExponent (rankTwoCoefficients e₀ e₁ e₂)) =
      unitRepresentativeProduct (signedFundSystem K) (binaryExponent c) := by
    simp [unitRepresentativeProduct, rankTwoSignedFundSystem, rankTwoFundSystem,
      rankTwoCoefficients, signedFundSystem, Fin.prod_univ_three, Fintype.prod_option]
    rw [hprod_fin]
    by_cases h₀ : c none = 0
    all_goals by_cases h₁ : c (some (Fin.cast hr.symm 0)) = 0
    all_goals by_cases h₂ : c (some (Fin.cast hr.symm 1)) = 0
    all_goals simp [binaryExponent, e₀, e₁, e₂, h₀, h₁, h₂]
  rw [hu]
  exact hz

/-- The same rank-two cover packaged for the character-separation interface. -/
theorem binaryUnitSquareCover_rankTwoFundSystem (K : Type*) [Field K] [NumberField K]
    (hr : Units.rank K = 2)
    (htorsion : ∀ ζ : (𝓞 K)ˣ, ζ ∈ Units.torsion K → ζ = 1 ∨ ζ = -1) :
    binaryUnitSquareCover (R := 𝓞 K) (K := K) (rankTwoSignedFundSystem K hr) := by
  intro v
  obtain ⟨e₀, e₁, e₂, z, hz⟩ := exists_rankTwo_square_cover K hr htorsion v
  exact ⟨rankTwoCoefficients e₀ e₁ e₂, z, hz⟩

/-- In odd degree the rank-two cover follows directly from the standard
Dirichlet and odd-degree torsion theorems. -/
theorem binaryUnitSquareCover_rankTwoFundSystem_of_odd_finrank
    (K : Type*) [Field K] [NumberField K]
    (hr : Units.rank K = 2) (hodd : Odd (Module.finrank ℚ K)) :
    binaryUnitSquareCover (R := 𝓞 K) (K := K) (rankTwoSignedFundSystem K hr) :=
  binaryUnitSquareCover_rankTwoFundSystem K hr fun ζ hζ =>
    Units.torsion_eq_one_or_neg_one_of_odd_finrank hodd ⟨ζ, hζ⟩

end
end Elkies28.K28UnitSquareCover
