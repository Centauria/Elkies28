import P13SolLocal
import P13SolArith
import NormalizedSquare

open Polynomial hiding eta
open NumberField IsDedekindDomain

namespace Elkies28.ThirteenLocalSquares

noncomputable section

open K28SmallResidueTwo.Thirteen K28EtaGenerator K28KummerWitnessData

private abbrev π₁ := Ideal.Quotient.mk vOne.asIdeal
private abbrev π₂ := Ideal.Quotient.mk vTwo.asIdeal

def pair (d : ℤ × ℤ) : O := z d.1 + z d.2 * eta

private lemma quot_int_emod {v : HeightOneSpectrum O}
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)})) (a : ℤ) :
    Ideal.Quotient.mk v.asIdeal (z (a % 13)) = Ideal.Quotient.mk v.asIdeal (z a) := by
  apply Ideal.Quotient.eq.mpr
  have hd : (13 : ℤ) ∣ a % 13 - a := by
    rw [Int.emod_def a 13]
    exact ⟨-(a/13), by ring⟩
  simpa only [map_sub] using int_mem hv hd

private lemma oneResidue_mul (a b : ℤ) : π₁ (z (a*b%13)) = π₁ (z a)*π₁ (z b) := by
  simp only [quot_int_emod liesOverOne, z, map_mul]

private lemma twoResidue_mul (a b : ℤ × ℤ) : π₂ (pair (mulQ a b)) = π₂ (pair a)*π₂ (pair b) := by
  have hq := (Ideal.Quotient.eq_zero_iff_mem (I := vTwo.asIdeal)).mpr etaQ_mem
  simp only [pair, mulQ, map_add, map_mul]
  rw [quot_int_emod liesOverTwo, quot_int_emod liesOverTwo]
  simp only [map_add, map_sub, map_mul, z, map_ofNat, map_pow] at hq ⊢
  linear_combination -(π₂ (z a.2) * π₂ (z b.2)) * hq

private lemma eval_chunks {S : Type*} [Monoid S] (ev : Stats → S)
    (hunit : ev Stats.unit = 1) (hmul : ∀ a b, ev (a.mul b) = ev a * ev b)
    (xss : List (List (ℤ × ℕ))) :
    ev (chunksStats xss) = (xss.flatten.map (ev ∘ rowStats)).prod := by
  have chunk (xs : List (ℤ × ℕ)) : ev (chunkStats xs) = (xs.map (ev ∘ rowStats)).prod := by
    induction xs with
    | nil => exact hunit
    | cons x xs ih => simp only [chunkStats, List.map_cons, List.prod_cons, hmul, ih, Function.comp_apply]
  induction xss with
  | nil => exact hunit
  | cons xs xss ih =>
    simp only [chunksStats, List.flatten_cons, List.map_append, List.prod_append, hmul, chunk, ih]

def oneDigit (x : ℤ × ℕ) : O := z (rowStats x).one

def twoDigit (x : ℤ × ℕ) : O := pair (rowStats x).two

private lemma oneChunks (xss : List (List (ℤ × ℕ))) :
    π₁ (xss.flatten.map oneDigit).prod = π₁ (z (chunksStats xss).one) := by
  rw [map_list_prod, List.map_map]
  exact (eval_chunks (fun d => π₁ (z d.one)) (by simp [Stats.unit, z])
    (fun a b => oneResidue_mul a.one b.one) xss).symm

private lemma twoChunks (xss : List (List (ℤ × ℕ))) :
    π₂ (xss.flatten.map twoDigit).prod = π₂ (pair (chunksStats xss).two) := by
  rw [map_list_prod, List.map_map]
  exact (eval_chunks (fun d => π₂ (pair d.two)) (by simp [Stats.unit, pair, z])
    (fun a b => twoResidue_mul a.two b.two) xss).symm

private lemma one_square_congr (xss : List (List (ℤ × ℕ))) (r : ℤ)
    (h : (chunksStats xss).one = r*r%13) :
    (xss.flatten.map oneDigit).prod - z r*z r ∈ vOne.asIdeal := by
  apply Ideal.Quotient.eq.mp
  rw [oneChunks, h, oneResidue_mul, map_mul]

private lemma two_square_congr (xss : List (List (ℤ × ℕ))) (r : ℤ × ℤ)
    (h : (chunksStats xss).two = mulQ r r) :
    (xss.flatten.map twoDigit).prod - pair r*pair r ∈ vTwo.asIdeal := by
  apply Ideal.Quotient.eq.mp
  rw [twoChunks, h, twoResidue_mul, map_mul]

private lemma one_inv_congr (r s : ℤ) (h : r*s%13 = 1) :
    z r*z s - 1 ∈ vOne.asIdeal := by
  apply Ideal.Quotient.eq.mp
  rw [map_mul, ← oneResidue_mul, h]
  simp [z]

private lemma two_inv_congr (r s : ℤ × ℤ) (h : mulQ r s = (1, 0)) :
    pair r*pair s - 1 ∈ vTwo.asIdeal := by
  apply Ideal.Quotient.eq.mp
  rw [map_mul, ← twoResidue_mul, h]
  simp [pair, z]

private lemma sum_const (α : Type*) (xs : List α) (n : ℕ) :
    (xs.map fun _ => n).sum = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_succ, Nat.add_comm, Nat.mul_comm]

local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-- Hensel on the actual completion, with the candidate root `13^(e*|xs|)*r`.
Its normalized digit is certified by `hd` and `hrs`, not by valuation parity. -/
private theorem lift_rows (v : HeightOneSpectrum O)
    (hv : v.asIdeal.LiesOver (Ideal.span {(13 : ℤ)}))
    (hram : v.asIdeal.ramificationIdx ℤ = 1)
    (xs : List (ℤ × ℕ)) (d : ℤ × ℕ → O) (e : ℕ) (r s : O)
    (hrs : r*s - 1 ∈ v.asIdeal) (hd : (xs.map d).prod - r*r ∈ v.asIdeal)
    (hrow : ∀ x : ℤ × ℕ, integralFactor x.1 x.2 - (13 : O)^(2*e) * d x ∈ v.asIdeal^(2*e+1)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v) (algebraMap O K28Cubic.K (integralProduct xs))) := by
  let n := e * xs.length
  let cand := (13 : O)^n * r
  let rows := xs.map fun x => (integralFactor x.1 x.2, 2*e, d x)
  have hrows : ∀ x ∈ rows, x.1 - (13 : O)^x.2.1 * x.2.2 ∈ v.asIdeal^(x.2.1+1) := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact hrow a
  have hprod := K28SquareAtPrecision.product_sub_pow_mul_product_mem
    v.asIdeal (13 : O) (thirteen_mem hv) 1 rows hrows
  simp only [rows, List.map_map, Function.comp_def, sum_const, Nat.mul_assoc] at hprod
  change integralProduct xs - (13 : O)^(2*n) * (xs.map d).prod ∈ v.asIdeal^(2*n+1) at hprod
  have hcorr : (13 : O)^(2*n) * ((xs.map d).prod - r*r) ∈ v.asIdeal^(2*n+1) := by
    simpa only [pow_succ] using Ideal.mul_mem_mul (Ideal.pow_mem_pow (thirteen_mem hv) (2*n)) hd
  have hout : integralProduct xs - cand*cand ∈ v.asIdeal^(2*n+1) := by
    have hsum := (v.asIdeal^(2*n+1)).add_mem hprod hcorr
    convert hsum using 1
    dsimp only [cand]
    rw [two_mul, pow_add]
    ring
  have hr : r ∉ v.asIdeal := by
    intro hr
    have h : (1 : O) ∈ v.asIdeal := by
      simpa using v.asIdeal.sub_mem (v.asIdeal.mul_mem_right s hr) hrs
    exact v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem h isUnit_one)
  have hrval : v.intValuation r = 1 := v.intValuation_eq_one_iff.mpr hr
  have hcand : v.intValuation cand = WithZero.exp (-(n : ℤ)) := by
    simp only [cand, map_mul, hrval, mul_one]
    simpa using PositivityScout.intValuation_natCast_pow_of_ramification_one v 13 hv hram n
  have htwo : (2 : O) ∉ v.asIdeal := by simpa only [z, map_ofNat] using int_not_mem hv 2 (by decide)
  have htwoval : v.intValuation (2 : O) = WithZero.exp (-(0 : ℤ)) := by
    simpa using v.intValuation_eq_one_iff.mpr htwo
  exact K28SquareAtPrecision.isSquare_of_sub_mul_mem_pow v 0 n htwoval _ cand hcand (by simpa using hout)

/-- Certify a genuine local square at the degree-one prime. -/
theorem isSquare_one_of_stats (xss : List (List (ℤ × ℕ))) (r s : ℤ)
    (hroot : (chunksStats xss).one = r*r%13) (hinv : r*s%13 = 1) :
    IsSquare (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap O K28Cubic.K (integralProduct xss.flatten))) := by
  apply lift_rows vOne liesOverOne vOne_ramification _ oneDigit 0 (z r) (z s)
    (one_inv_congr r s hinv) (one_square_congr xss r hroot)
  rintro ⟨a,n⟩
  simpa [oneDigit, rowStats] using one_row a n

/-- Certify a genuine local square at the degree-two prime. -/
theorem isSquare_two_of_stats (xss : List (List (ℤ × ℕ))) (r s : ℤ × ℤ)
    (hroot : (chunksStats xss).two = mulQ r r) (hinv : mulQ r s = (1, 0)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap O K28Cubic.K (integralProduct xss.flatten))) := by
  apply lift_rows vTwo liesOverTwo vTwo_ramification _ twoDigit 1 (pair r) (pair s)
    (two_inv_congr r s hinv) (two_square_congr xss r hroot)
  rintro ⟨a,n⟩
  exact two_row a n

#print axioms isSquare_one_of_stats
#print axioms isSquare_two_of_stats

end
end Elkies28.ThirteenLocalSquares
