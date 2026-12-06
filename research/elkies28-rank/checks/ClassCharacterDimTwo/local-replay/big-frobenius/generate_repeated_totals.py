from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TEXT = (ROOT / 'LargeRamified/src/K28KummerWitnessData.lean').read_text(encoding='utf-8')

P = {
    'p1': ('ElkiesBK.P1', 315574902691581877528345013999136728634663121),
    'p2': ('ElkiesBK.P2', 376018840263193489397987439236873583997122096511452343225772113000611087671413),
}
R = {
    ('p1', 110): 245226257260082696838477978018084790050921725,
    ('p1', 101): 260829502418498954760264657106947733335795859,
    ('p2', 110): 281456770003105014633269508867217194125926834297245469357710205749497065069104,
    ('p2', 101): 22452752485502298244384084080648519706555664852550478818589177778657470059639,
}
ROOT_T = {
    ('p1', 110): (90871562226633348189941767024065316461205925,
                  10608488600347133205237346545474228394172904),
    ('p2', 101): (318042951740486720897598418250727039076137701044738868385484442741223855559267,
                  144460850329784113867612388584194846390700226499033917495059843740234226291809),
}
BIT = {('p1',110):0, ('p1',101):1, ('p2',110):1, ('p2',101):0}
W = {'p1':'Elkies28.LargeRamifiedDecompositions.P1', 'p2':'Elkies28.LargeRamifiedDecompositions.P2'}

out = ['''import RepeatedPrimeAllChunks
import BigPrimeTotals

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

open NumberField IsDedekindDomain

namespace Elkies28.BigFrobenius

noncomputable section

local instance : Algebra K28Cubic.K New.Ω := (New.Ω.fieldEmb K28Cubic.K).toAlgebra
local instance : Fact (Nat.Prime ElkiesBK.P1) := ⟨Elkies28.Pratt.prime_P1⟩
local instance : Fact (Nat.Prime ElkiesBK.P2) := ⟨Elkies28.Pratt.prime_P2⟩

local instance : Fact (Irreducible (Elkies28.E28Norm.e28Factor : Polynomial ℚ)) :=
  ⟨Elkies28.E28Norm.e28Factor.irreducible⟩
local instance : IsDedekindDomain Elkies28.FactorRingTransport.FactorIntegers :=
  ElkiesDescent.e28Normal.isDedekindDomain_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor
local instance : IsFractionRing Elkies28.FactorRingTransport.FactorIntegers
    Elkies28.FactorRingTransport.FactorField :=
  ElkiesDescent.e28Normal.isFractionRing_ringOfIntegersFactor (𝓞 ℚ)
    Elkies28.E28Norm.e28Factor

open New WithZero Elkies28 K28KummerWitnessData
open Elkies28.K28ActualCharacterData
open Elkies28.K28ActualKummerCharacter
open Elkies28.LargeRamifiedFactorCover

/-- Aggregate arbitrary residue-homomorphism images over flattened chunks. -/
theorem residueHom_integralProduct_flatten {p : ℕ} (hom : 𝓞 K28Cubic.K →+* ZMod p)
    (chunks : List (List (ℤ × ℕ))) :
    hom (integralProduct chunks.flatten) =
      (chunks.map fun data => hom (integralProduct data)).prod := by
  induction chunks with
  | nil => simp [integralProduct]
  | cons data rest ih =>
      rw [show (data :: rest).flatten = data ++ rest.flatten from rfl,
        integralProduct_append, map_mul, ih, List.map_cons, List.prod_cons]

/-- The two genuine repeated ramified places are odd. -/
theorem two_notMem_p1 : (2 : 𝓞 K28Cubic.K) ∉
    Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal := by
  intro hmem
  letI : Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal.LiesOver
      (Ideal.span {(ElkiesBK.P1 : ℤ)}) :=
    Elkies28.LargeRamifiedDecompositions.P1.w_isPrimeOver
  have hu : (2 : ℤ) ∈ Ideal.under ℤ Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal :=
    (Ideal.mem_under ℤ Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal).2 (by simpa using hmem)
  rw [← Ideal.LiesOver.over
      (p := Ideal.span {(ElkiesBK.P1 : ℤ)})
      (P := Elkies28.LargeRamifiedDecompositions.P1.w.asIdeal),
    Ideal.mem_span_singleton] at hu
  norm_num [ElkiesBK.P1] at hu

theorem two_notMem_p2 : (2 : 𝓞 K28Cubic.K) ∉
    Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal := by
  intro hmem
  letI : Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal.LiesOver
      (Ideal.span {(ElkiesBK.P2 : ℤ)}) :=
    Elkies28.LargeRamifiedDecompositions.P2.w_isPrimeOver
  have hu : (2 : ℤ) ∈ Ideal.under ℤ Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal :=
    (Ideal.mem_under ℤ Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal).2 (by simpa using hmem)
  rw [← Ideal.LiesOver.over
      (p := Ideal.span {(ElkiesBK.P2 : ℤ)})
      (P := Elkies28.LargeRamifiedDecompositions.P2.w.asIdeal),
    Ideal.mem_span_singleton] at hu
  norm_num [ElkiesBK.P2] at hu
''']

for tag in ('p1','p2'):
    ptext, p = P[tag]
    exponent = (p - 1)//2
    out.append(f'''\n/-- Euler nonsquare criterion at the real {tag} prime. -/
theorem {tag}_nonsquare_of_euler (a : ℕ)
    (ha0 : (a : ZMod {ptext}) ≠ 0)
    (heuler : (a : ZMod {ptext}) ^ {exponent} = -1) :
    ¬ IsSquare (a : ZMod {ptext}) := by
  intro hs
  have hp := (FiniteField.isSquare_iff (F := ZMod {ptext})
    (by simp [ZMod.ringChar_zmod_n, {ptext}] : ringChar (ZMod {ptext}) ≠ 2) ha0).1 hs
  norm_num [{ptext}] at hp
  rw [heuler] at hp
  have hc := ZMod.neg_one_eq_one_iff.mp hp
  norm_num [{ptext}] at hc
''')
    for chi in (110,101):
        names = re.findall(rf'(?m)^def (chi{chi}_chunk_\d+) :', TEXT)
        assert len(names) == 158
        chunk_names = ',\n    '.join(f'{name}_{tag}Residue' for name in names)
        r = R[tag,chi]
        out.append(f'''\n/-- Total residue of the genuine χ{chi} relation product at {tag}. -/
theorem chi{chi}_data_{tag}Residue :
    {tag}ResidueHom (integralProduct chi{chi}_data) = ({r} : ZMod {ptext}) := by
  rw [chi{chi}_data, residueHom_integralProduct_flatten, chi{chi}_chunks]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    {chunk_names}]
  decide

theorem chi{chi}_integral_{tag}Residue :
    {tag}ResidueHom chi{chi}_integral = ({r} : ZMod {ptext}) := by
  exact chi{chi}_data_{tag}Residue

theorem chi{chi}_integral_notMem_{tag} :
    chi{chi}_integral ∉ {W[tag]}.w.asIdeal := by
  intro hm
  have hz := (New.algebraMap_ResField_eq_zero).2 hm
  have he : {tag}ResidueHom chi{chi}_integral = 0 := by
    rw [{tag}ResidueHom_apply, hz]
  rw [chi{chi}_integral_{tag}Residue] at he
  exact (by decide : ({r} : ZMod {ptext}) ≠ 0) he

theorem chi{chi}_valuation_{tag} :
    {W[tag]}.w.valuation K28Cubic.K (chi{chi}_integral : K28Cubic.K) = 1 := by
  rw [← New.v_algebraMap_eq_valuation]
  exact New.v_algebraMap_eq_one chi{chi}_integral_notMem_{tag}
''')
        if BIT[tag,chi] == 1:
            out.append(f'''\ntheorem chi{chi}_{tag}_euler :
    ({r} : ZMod {ptext}) ^ {exponent} = -1 := by
  change ((({r} : ℕ) : ZMod {ptext}) ^ {exponent} = -1)
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Mathlib.Tactic.Primality.powMod_def,
    show Mathlib.Tactic.Primality.powMod {r} {exponent} {p} = {p-1} by
      norm_num [Mathlib.Tactic.Primality.powMod]]
  rw [show {p-1} = {p} - 1 by norm_num, Nat.cast_pred (by norm_num),
    ZMod.natCast_self, zero_sub]

theorem chi{chi}_integral_nonsquare_zmod_{tag} :
    ¬ IsSquare ({tag}ResidueHom chi{chi}_integral) := by
  rw [chi{chi}_integral_{tag}Residue]
  exact {tag}_nonsquare_of_euler {r} (by decide) chi{chi}_{tag}_euler

theorem chi{chi}_integral_nonsquare_residue_{tag} :
    ¬ IsSquare (algebraMap (𝓞 K28Cubic.K) (New.ResField {W[tag]}.w)
      chi{chi}_integral) := by
  intro hs
  apply chi{chi}_integral_nonsquare_zmod_{tag}
  rw [{tag}ResidueHom_apply]
  exact hs.map {tag}ResidueEquiv.symm.toMonoidHom

/-- Actual ordinary character evaluation at {tag}: bit one. -/
theorem ordinaryCharacter_chi{chi}_{tag}_eq_one
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi{chi}Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi{chi}Unit.val)) :
    ordinaryCharacter chi{chi}Unit chi{chi}Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq {W[tag]}.w.classGroupMk =
        Multiplicative.ofAdd 1 := by
  unfold ordinaryCharacter
  apply quadClassCharacter_classGroupMk_eq_one_of_not_isSquare_residue
    (x := chi{chi}_integral)
  · exact chi{chi}Unit_value
  · exact two_notMem_{tag}
  · rw [chi{chi}Unit_value, chi{chi}_valuation_{tag}]
    simp
  · exact chi{chi}_integral_nonsquare_residue_{tag}
''')
        else:
            s,t = ROOT_T[tag,chi]
            out.append(f'''\n/-- Modular square-root/inverse certificate for the zero bit at {tag}. -/
theorem chi{chi}_{tag}Residue_mul_inv_sq :
    algebraMap (𝓞 K28Cubic.K) (New.ResField {W[tag]}.w) chi{chi}_integral *
      (algebraMap ℤ (New.ResField {W[tag]}.w) ({t} : ℤ)) ^ 2 = 1 := by
  apply {tag}ResidueEquiv.symm.injective
  simp only [map_mul, map_pow, map_one, map_intCast]
  change ({tag}ResidueHom chi{chi}_integral) * ({t} : ZMod {ptext}) ^ 2 = 1
  rw [chi{chi}_integral_{tag}Residue]
  decide

/-- Actual ordinary character evaluation at {tag}: bit zero, via Hensel. -/
theorem ordinaryCharacter_chi{chi}_{tag}_eq_zero
    (heven : ∀ v ∉ smallKPlaces,
      Even ((v.valuation K28Cubic.K) chi{chi}Unit.val).log)
    (hsq : ∀ v ∈ smallKPlaces,
      IsSquare (algebraMap K28Cubic.K (New.LocField v) chi{chi}Unit.val)) :
    ordinaryCharacter chi{chi}Unit chi{chi}Unit_totallyPositive
      two_notMem_of_notMem_smallKPlaces heven hsq {W[tag]}.w.classGroupMk =
        Multiplicative.ofAdd 0 := by
  unfold ordinaryCharacter
  apply quadClassCharacter_classGroupMk_eq_zero_of_isSquare_residue
    (x := chi{chi}_integral) (t := {t})
  · exact chi{chi}Unit_value
  · exact two_notMem_{tag}
  · rw [chi{chi}Unit_value, chi{chi}_valuation_{tag}]
    simp
  · exact chi{chi}_{tag}Residue_mul_inv_sq
''')

for tag in ('p1','p2'):
    for chi in (110,101):
        suffix = 'zero' if BIT[tag,chi] == 0 else 'one'
        out.append(f'\n#print axioms Elkies28.BigFrobenius.chi{chi}_data_{tag}Residue\n')
        out.append(f'#print axioms Elkies28.BigFrobenius.ordinaryCharacter_chi{chi}_{tag}_eq_{suffix}\n')
out.append('\nend\nend Elkies28.BigFrobenius\n')
(HERE / 'RepeatedPrimeTotals.lean').write_text('\n'.join(out), encoding='utf-8')
print('wrote RepeatedPrimeTotals.lean')
