import K28RetainedResidueCertificate
import K28RetainedResidueLocalSquare
import K28ActualTwoTorsionShort
import K28RootDatumAdapter
import K28ZModBinaryPower
import K28Audit.AxiomCheck

/-!
# Real local residue semantics for the selected retained GF(2) certificate.

This module concerns only residue squares and the corresponding actual local fields.
It does not prove ordinary mod-two generation, nonvanishing delta, positivity of a
short unit, an ordinary Hecke character, or any original class-group rank statement.
The external replay is used only to generate explicit finite residue/power tapes.
Lean rechecks every relevant identity from the actual source data.
-/

open NumberField IsDedekindDomain
open scoped NumberField

namespace Elkies28.K28RetainedResidueSemantics

noncomputable section

open K28Cubic (K c1 k)
open K28EtaGenerator (xiD)
open K28IntegralTriple
open K28ActualTwoTorsionShort
open K28RetainedResidueCertificate

set_option maxHeartbeats 1600000
set_option maxRecDepth 1000000

local instance : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩

/-- The real root datum carried by a selected retained certificate. -/
noncomputable def datumAt (j : Fin 20) : Elkies28.K28RootDatum.Datum :=
  K28RootDatumAdapter.toDatum (rootCertificate j)

/-- The retained ordinary prime is the selected certificate's actual prime. -/
theorem primeIdentity (j : Fin 20) :
    K28OrdinaryPresentation.ordinaryPrime (retainedCoordinate j) = (datumAt j).primeIdeal := by
  calc
    _ = K28CompactRoot.primeOfCert (rootCertificate j) :=
      ordinaryPrime_at_retainedCoordinate j
    _ = _ := K28RootDatumAdapter.primeOfCert_toDatum _

/-- A root datum above an odd rational prime does not contain two. -/
theorem two_not_mem_of_ne_two (d : Elkies28.K28RootDatum.Datum)
    (hp : d.rationalPrime ≠ 2) : (2 : 𝓞 K) ∉ d.primeIdeal.asIdeal := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  letI : d.primeIdeal.asIdeal.LiesOver (Ideal.span {(d.rationalPrime : ℤ)}) :=
    d.primeIdeal_mem.2
  intro h
  have hunder : (2 : ℤ) ∈ d.primeIdeal.asIdeal.under ℤ := by
    change algebraMap ℤ (𝓞 K) (2 : ℤ) ∈ d.primeIdeal.asIdeal
    simpa only [map_ofNat] using h
  rw [← Ideal.LiesOver.over (A := ℤ) (P := d.primeIdeal.asIdeal)
    (p := Ideal.span {(d.rationalPrime : ℤ)})] at hunder
  have hd : (d.rationalPrime : ℤ) ∣ (2 : ℤ) := Ideal.mem_span_singleton.mp hunder
  have hn : d.rationalPrime ∣ 2 := by exact_mod_cast hd
  have hle : d.rationalPrime ≤ 2 := Nat.le_of_dvd (by decide) hn
  exact hp (Nat.le_antisymm hle d.prime.two_le)

/-! ## Phase one: the single real certificate at retained position zero. -/

@[simp] theorem datumAt_zero : datumAt 0 = Elkies28.K28R000.datum003 := rfl

@[simp] theorem datumAt_zero_rationalPrime : (datumAt 0).rationalPrime = 41 := rfl

theorem candidate_prime_absNorm :
    (K28OrdinaryPresentation.ordinaryPrime (retainedCoordinate 0)).asIdeal.absNorm = 41 := by
  rw [primeIdentity, Elkies28.K28RootDatum.Datum.primeIdeal_absNorm]
  rfl

theorem candidate_prime_inertiaDeg :
    (K28OrdinaryPresentation.ordinaryPrime (retainedCoordinate 0)).asIdeal.inertiaDeg ℤ = 1 := by
  rw [primeIdentity, Elkies28.K28RootDatum.Datum.primeIdeal_inertia]

theorem candidate_two_not_mem :
    (2 : 𝓞 K) ∉ (K28OrdinaryPresentation.ordinaryPrime
      (retainedCoordinate 0)).asIdeal := by
  rw [primeIdentity]
  exact two_not_mem_of_ne_two _ (by decide)

/-- The checked eta residue for the p=41, translated-root=0 datum. -/
def candidateEtaResidue : ℕ := 39

theorem candidate_eta_root :
    (c1 : ZMod (datumAt 0).rationalPrime) * (candidateEtaResidue : ZMod (datumAt 0).rationalPrime) =
      ((datumAt 0).translatedRoot : ZMod (datumAt 0).rationalPrime) ^ 2 -
      (k : ZMod (datumAt 0).rationalPrime) * ((datumAt 0).translatedRoot : ZMod (datumAt 0).rationalPrime) -
      2 * (xiD : ZMod (datumAt 0).rationalPrime) := by
  decide+kernel

/-- The explicit integer residue representative for each short integral triple. -/
def candidateResidues : Fin 22 → ℕ :=
  ![24, 31, 17, 12, 11, 5, 3, 29, 30, 1, 6, 8, 17, 28, 25, 40, 19, 5, 37, 33, 28, 7]

theorem candidate_residue (i : Fin 22) :
    (datumAt 0).residueMap (eval (shortZ i)) =
      (candidateResidues i : ZMod (datumAt 0).rationalPrime) := by
  fin_cases i <;>
    rw [residueMap_eval _ candidateEtaResidue candidate_eta_root] <;>
    decide

theorem candidate_residue_ne_zero (i : Fin 22) :
    (datumAt 0).residueMap (eval (shortZ i)) ≠ 0 := by
  fin_cases i <;> rw [candidate_residue] <;> decide

/-- Each list closes by a named, independently kernel-checked numerical theorem;
this avoids a 22-way large simultaneous elaboration. -/
private theorem candidate_character_0 :
    (quadraticChar (ZMod 41) (24 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (24 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_1 :
    (quadraticChar (ZMod 41) (31 : ZMod 41) = 1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (31 : ZMod 41) (1 : ZMod 41) [false, false, true, false, true] (1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_2 :
    (quadraticChar (ZMod 41) (17 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (17 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_3 :
    (quadraticChar (ZMod 41) (12 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (12 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_4 :
    (quadraticChar (ZMod 41) (11 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (11 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_5 :
    (quadraticChar (ZMod 41) (5 : ZMod 41) = 1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (5 : ZMod 41) (1 : ZMod 41) [false, false, true, false, true] (1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_6 :
    (quadraticChar (ZMod 41) (3 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (3 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_7 :
    (quadraticChar (ZMod 41) (29 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (29 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_8 :
    (quadraticChar (ZMod 41) (30 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (30 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_9 :
    (quadraticChar (ZMod 41) (1 : ZMod 41) = 1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (1 : ZMod 41) (1 : ZMod 41) [false, false, true, false, true] (1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_10 :
    (quadraticChar (ZMod 41) (6 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (6 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_11 :
    (quadraticChar (ZMod 41) (8 : ZMod 41) = 1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (8 : ZMod 41) (1 : ZMod 41) [false, false, true, false, true] (1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_12 :
    (quadraticChar (ZMod 41) (17 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (17 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_13 :
    (quadraticChar (ZMod 41) (28 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (28 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_14 :
    (quadraticChar (ZMod 41) (25 : ZMod 41) = 1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (25 : ZMod 41) (1 : ZMod 41) [false, false, true, false, true] (1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_15 :
    (quadraticChar (ZMod 41) (40 : ZMod 41) = 1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (40 : ZMod 41) (1 : ZMod 41) [false, false, true, false, true] (1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_16 :
    (quadraticChar (ZMod 41) (19 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (19 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_17 :
    (quadraticChar (ZMod 41) (5 : ZMod 41) = 1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (5 : ZMod 41) (1 : ZMod 41) [false, false, true, false, true] (1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_18 :
    (quadraticChar (ZMod 41) (37 : ZMod 41) = 1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (37 : ZMod 41) (1 : ZMod 41) [false, false, true, false, true] (1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_19 :
    (quadraticChar (ZMod 41) (33 : ZMod 41) = 1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (33 : ZMod 41) (1 : ZMod 41) [false, false, true, false, true] (1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_20 :
    (quadraticChar (ZMod 41) (28 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (28 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
private theorem candidate_character_21 :
    (quadraticChar (ZMod 41) (7 : ZMod 41) = -1) := by
  letI : Fact (Nat.Prime 41) := ⟨Elkies28.K28R000.prime_41⟩
  exact K28ZModBinaryPower.quadraticChar_eq_of_stagedPow
    (7 : ZMod 41) (40 : ZMod 41) [false, false, true, false, true] (-1)
    (by decide) (by decide) (by decide) (by decide) (by decide)
theorem candidate_quadraticChar (i : Fin 22) :
    quadraticChar (ZMod (datumAt 0).rationalPrime)
      ((datumAt 0).residueMap (eval (shortZ i))) =
      if residueDetectionMatrix 0 i = 0 then 1 else -1 := by
  letI : Fact (datumAt 0).rationalPrime.Prime := ⟨(datumAt 0).prime⟩
  fin_cases i <;> rw [candidate_residue]
  · exact candidate_character_0
  · exact candidate_character_1
  · exact candidate_character_2
  · exact candidate_character_3
  · exact candidate_character_4
  · exact candidate_character_5
  · exact candidate_character_6
  · exact candidate_character_7
  · exact candidate_character_8
  · exact candidate_character_9
  · exact candidate_character_10
  · exact candidate_character_11
  · exact candidate_character_12
  · exact candidate_character_13
  · exact candidate_character_14
  · exact candidate_character_15
  · exact candidate_character_16
  · exact candidate_character_17
  · exact candidate_character_18
  · exact candidate_character_19
  · exact candidate_character_20
  · exact candidate_character_21
/-- The signed residue character is exactly the selected local square criterion. -/
theorem candidate_localSquare_iff (i : Fin 22) :
    IsSquare (algebraMap K28Cubic.K (New.LocField
      (K28OrdinaryPresentation.ordinaryPrime (retainedCoordinate 0)))
      (shortUnit i : K28Cubic.K)) ↔ residueDetectionMatrix 0 i = 0 := by
  rw [primeIdentity]
  rw [coe_shortUnit]
  rw [← K28RetainedResidueLocalSquare.Datum.isSquare_residue_iff_isSquare_algebraMap
    (datumAt 0) (candidate_two_not_mem) _ (candidate_residue_ne_zero i)]
  rw [← quadraticChar_one_iff_isSquare (candidate_residue_ne_zero i), candidate_quadraticChar]
  by_cases h : residueDetectionMatrix 0 i = 0 <;> simp [h]

#print sig datumAt
#print sig primeIdentity
#print sig candidate_residue
#print sig candidate_residue_ne_zero
#print sig candidate_quadraticChar
#print sig candidate_localSquare_iff
assert_axioms_only datumAt primeIdentity two_not_mem_of_ne_two candidate_prime_absNorm
  candidate_prime_inertiaDeg candidate_two_not_mem candidate_eta_root candidate_residue
  candidate_residue_ne_zero candidate_quadraticChar candidate_localSquare_iff

end
end Elkies28.K28RetainedResidueSemantics
