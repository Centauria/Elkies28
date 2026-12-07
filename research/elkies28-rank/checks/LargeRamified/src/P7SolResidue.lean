import P7SolLocal
import P7SolArithmetic

/-! Interpret the computed digits in the two residue rings of the genuine primes. -/

open NumberField IsDedekindDomain

namespace Elkies28.SevenLocalSquares
noncomputable section
open K28SmallResidueTwo.Seven K28PrimeSeven

lemma quotient_seven_zero {I : Ideal O} (h : (7 : O) ∈ I) : (7 : O ⧸ I) = 0 := by
  simpa only [map_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr h

lemma nat_mod_seven {I : Ideal O} (h : (7 : O) ∈ I) (n : ℕ) :
    ((n % 7 : ℕ) : O ⧸ I) = n := by
  have he := congrArg (fun k : ℕ => (k : O ⧸ I)) (Nat.mod_add_div n 7)
  push_cast at he
  simpa only [quotient_seven_zero h, zero_mul, add_zero] using he

lemma int_mod_seven {I : Ideal O} (h : (7 : O) ∈ I) (n : ℤ) :
    ((n % 7).toNat : O ⧸ I) = n := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg n (by decide : (7 : ℤ) ≠ 0)),
    Int.emod_def]
  push_cast
  rw [quotient_seven_zero h, zero_mul, sub_zero]

lemma sub_mem_of_mk_eq {I : Ideal O} {a b : O}
    (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) : a - b ∈ I := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, h, sub_self]

abbrev Q1 := O ⧸ vOne.asIdeal
abbrev Q2 := O ⧸ vTwo.asIdeal

def oneRep (d : Digits) : O := d.one

def twoRep (d : Digits) : O := (d.two0 : O) + (d.two1 : O)*eta

def oneEval (d : Digits) : Q1 := d.one

def twoEval (d : Digits) : Q2 := (d.two0 : Q2) + (d.two1 : Q2)*Ideal.Quotient.mk _ eta

lemma oneEval_rep (d : Digits) : oneEval d = Ideal.Quotient.mk _ (oneRep d) := by
  simp only [oneEval, oneRep, map_natCast]

lemma twoEval_rep (d : Digits) : twoEval d = Ideal.Quotient.mk _ (twoRep d) := by
  simp only [twoEval, twoRep, map_add, map_mul, map_natCast]

lemma oneEval_mul (x y : Digits) : oneEval (x.mul y) = oneEval x * oneEval y := by
  simp only [oneEval, Digits.mul, nat_mod_seven seven_one_mem, Nat.cast_mul]

lemma twoEval_mul (x y : Digits) : twoEval (x.mul y) = twoEval x * twoEval y := by
  let t : Q2 := Ideal.Quotient.mk _ eta
  have ht : t^2 + 4*t + 1 = 0 := by
    simpa only [t, map_add, map_pow, map_mul, map_ofNat, map_one] using
      Ideal.Quotient.eq_zero_iff_mem.mpr etaQ_mem
  have h7 : (7 : Q2) = 0 := quotient_seven_zero seven_two_mem
  have hq : t^2 = 3*t + 6 := by linear_combination ht - (t+1)*h7
  simp only [twoEval, Digits.mul, nat_mod_seven seven_two_mem]
  push_cast
  change ((x.two0 : Q2)*y.two0 + 6*x.two1*y.two1) +
    (x.two0*y.two1 + x.two1*y.two0 + 3*x.two1*y.two1)*t =
    (x.two0+x.two1*t)*(y.two0+y.two1*t)
  linear_combination -((x.two1 : Q2)*y.two1)*hq

lemma oneEval_unit : oneEval Digits.unit = 1 := rfl

lemma twoEval_unit : twoEval Digits.unit = 1 := by simp [twoEval, Digits.unit]

def oneDigit (x : ℤ × ℕ) : O := z ((x.2 : ℤ) + 1)

def twoDigit (x : ℤ × ℕ) : O := z (-3*x.1) + z (3*((x.2 : ℤ)+1))*eta

lemma oneEval_row (x : ℤ × ℕ) : oneEval (rowDigits x) = Ideal.Quotient.mk _ (oneDigit x) := by
  simp only [oneEval, rowDigits, nat_mod_seven seven_one_mem, oneDigit, z,
    map_add, map_one, map_natCast]
  push_cast <;> rfl

lemma twoEval_row (x : ℤ × ℕ) : twoEval (rowDigits x) = Ideal.Quotient.mk _ (twoDigit x) := by
  simp only [twoEval, rowDigits, int_mod_seven seven_two_mem, nat_mod_seven seven_two_mem,
    twoDigit, z, algebraMap_int_eq, eq_intCast, map_intCast, map_add, map_mul]
  push_cast
  rw [nat_mod_seven seven_two_mem]
  push_cast <;> rfl

lemma eval_foldl {A M : Type*} [Monoid M] (f : Digits → M)
    (hf : ∀ x y, f (x.mul y) = f x * f y) (g : A → Digits) (xs : List A) (a : Digits) :
    f (xs.foldl (fun e x => e.mul (g x)) a) =
      f a * (xs.map (fun x => f (g x))).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, hf, List.map_cons, List.prod_cons, mul_assoc]

lemma eval_chunks {I : Ideal O} (f : Digits → O ⧸ I)
    (hf : ∀ x y, f (x.mul y) = f x * f y) (hu : f Digits.unit = 1)
    (w : ℤ × ℕ → O) (hw : ∀ x, f (rowDigits x) = Ideal.Quotient.mk I (w x))
    (xss : List (List (ℤ × ℕ))) :
    f (chunksDigits xss) = Ideal.Quotient.mk I ((xss.flatten.map w).prod) := by
  have hd (xs : List (ℤ × ℕ)) : f (dataDigits xs) =
      (xs.map (fun x => Ideal.Quotient.mk I (w x))).prod := by
    rw [dataDigits, eval_foldl f hf, hu, one_mul]
    simp only [hw]
  rw [chunksDigits, eval_foldl f hf, hu, one_mul, map_list_prod, List.map_map]
  simp only [hd, Function.comp_def]
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp only [List.flatten_cons, List.map_cons, List.prod_cons, List.map_append,
      List.prod_append, ih]

lemma oneEval_chunks (xss : List (List (ℤ × ℕ))) :
    oneEval (chunksDigits xss) = Ideal.Quotient.mk _ ((xss.flatten.map oneDigit).prod) :=
  eval_chunks oneEval oneEval_mul oneEval_unit oneDigit oneEval_row xss

lemma twoEval_chunks (xss : List (List (ℤ × ℕ))) :
    twoEval (chunksDigits xss) = Ideal.Quotient.mk _ ((xss.flatten.map twoDigit).prod) :=
  eval_chunks twoEval twoEval_mul twoEval_unit twoDigit twoEval_row xss

end
end Elkies28.SevenLocalSquares
