import K28NineteenPrimes
import K28NineteenUniformizerSquare
import Delta19Root15Evenness

open NumberField IsDedekindDomain
open Elkies28.K28PrimeThree Elkies28.K28KummerWitnessData

namespace Elkies28.K28Nineteen.Simple

open Elkies28.K28Evenness.Prime19Root15 Elkies28.PositivityScout

local notation "z" => algebraMap ℤ R
local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
local instance : simple.asIdeal.LiesOver (Ideal.span {(19 : ℤ)}) := simple_liesOver

private lemma two_not_mem : (2 : R) ∉ simple.asIdeal := by
  intro hm
  have hz : (2 : ℤ) ∈ Ideal.under ℤ simple.asIdeal :=
    (Ideal.mem_under ℤ simple.asIdeal).2 (by simpa using hm)
  rw [← Ideal.LiesOver.over (p := Ideal.span {(19 : ℤ)}) (P := simple.asIdeal),
    Ideal.mem_span_singleton] at hz
  norm_num at hz

private lemma cast_mem_of_dvd (x : ℤ) (h : (19 : ℤ) ∣ x) : z x ∈ simple.asIdeal := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, map_ofNat]
  exact simple.asIdeal.mul_mem_right (z c) nineteen_mem

/-- The simple prime is the genuine delta-root 15, at which theta reduces to 18. -/
def rowDigit (x : ℤ × ℕ) : ℤ := x.1 * K28Cubic.c1 - ((x.2 : ℤ) + 1) * (K28Cubic.k + 18)

private lemma row_mem (x : ℤ × ℕ) : integralFactor x.1 x.2 - z (rowDigit x) ∈ simple.asIdeal := by
  have heq : integralFactor x.1 x.2 - z (rowDigit x) =
      z (-((x.2 : ℤ) + 1)) * (theta - z 18) := by
    rw [integralFactor_eq_linear]
    simp only [rowDigit, map_sub, map_mul, map_neg, map_add]
    ring
  rw [heq]
  exact Ideal.mul_mem_left _ _ theta_sub_eighteen_mem

def chunkStats (xs : List (ℤ × ℕ)) : ZMod 19 := (xs.map fun x => (rowDigit x : ZMod 19)).prod

def chunksStats (xss : List (List (ℤ × ℕ))) : ZMod 19 := (xss.map chunkStats).prod

private lemma chunksStats_flatten (xss : List (List (ℤ × ℕ))) :
    chunksStats xss = chunkStats xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simpa only [chunksStats, chunkStats, List.map_cons, List.prod_cons, List.flatten_cons,
      List.map_append, List.prod_append] using congrArg (fun d => chunkStats xs * d) ih

private lemma prod_sub_mem (xs : List (ℤ × ℕ)) :
    integralProduct xs - (xs.map fun x => z (rowDigit x)).prod ∈ simple.asIdeal := by
  induction xs with
  | nil => simp [integralProduct]
  | cons x xs ih =>
    simp only [integralProduct, List.map_cons, List.prod_cons] at ih ⊢
    have h := simple.asIdeal.add_mem
      (simple.asIdeal.mul_mem_right ((xs.map fun x => z (rowDigit x)).prod) (row_mem x))
      (simple.asIdeal.mul_mem_left (integralFactor x.1 x.2) ih)
    convert h using 1
    ring

private lemma digit_prod_sub_mem (xs : List (ℤ × ℕ)) (u : ℤ)
    (h : chunkStats xs = (u : ZMod 19)) :
    (xs.map fun x => z (rowDigit x)).prod - z u ∈ simple.asIdeal := by
  have hCast : (Int.castRingHom (ZMod 19)) (xs.map rowDigit).prod = chunkStats xs := by
    rw [map_list_prod, List.map_map]
    rfl
  have hd : (19 : ℤ) ∣ (xs.map rowDigit).prod - u :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub u ((xs.map rowDigit).prod) 19).mp (hCast.trans h).symm
  simpa only [map_sub, map_list_prod, List.map_map, Function.comp_def] using
    cast_mem_of_dvd _ hd

/-- The residue is a nonzero square, so odd Hensel lifting gives a square of
    the original integral product in the completion (no scaling needed). -/
theorem isSquare_of_chunksStats (xss : List (List (ℤ × ℕ)))
    (r s : ℤ) (hrs : (19 : ℤ) ∣ r * s - 1)
    (h : chunksStats xss = ((r * r : ℤ) : ZMod 19)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField simple)
      (algebraMap R K28Cubic.K (integralProduct xss.flatten))) := by
  have hi : z r * z s - 1 ∈ simple.asIdeal := by
    simpa only [map_sub, map_mul, map_one] using cast_mem_of_dvd _ hrs
  have hu : integralProduct xss.flatten - z r * z r ∈ simple.asIdeal := by
    have hd := digit_prod_sub_mem xss.flatten (r * r) ((chunksStats_flatten xss).symm.trans h)
    have hsum := simple.asIdeal.add_mem (prod_sub_mem xss.flatten) hd
    simpa only [sub_add_sub_cancel, map_mul] using hsum
  have hp : simple.intValuation (19 : R) = WithZero.exp (-1) := by
    simpa using intValuation_natCast_pow_of_ramification_one simple 19 simple_liesOver
      simple_ramification 1
  exact UniformizerSquare.isSquare_algebraMap_of_uniformizer_pow_normalized_residue
    simple two_not_mem 19 (z r) (z s) _ 0 (by norm_num) hp hi (by simpa using hu)

#print axioms isSquare_of_chunksStats

end Elkies28.K28Nineteen.Simple
