import K28DyadicQuadratic

/-! Finite residue arithmetic for the actual ramified dyadic completion.
The reductions are justified by `delta_quadratic_mem` in the maximal order;
no replacement class group or field is used. -/

open NumberField IsDedekindDomain WithZero
open Elkies28.IntermediatePrimes Elkies28.K28KummerWitnessData

namespace Elkies28.RamifiedTwoRepair
noncomputable section

local notation "O" => 𝓞 K28Cubic.K
local notation "P" => ramifiedTwo.asIdeal
local notation "δ" => delta

abbrev Row := ℤ × ℕ
abbrev Pair := ℤ × ℤ

private def reducePair (r : Pair) : Pair := (r.1 % 8, r.2 % 8)

/-- Multiplication of representatives modulo 8 using `δ² = -2`. -/
def mulPair (r s : Pair) : Pair :=
  reducePair (r.1 * s.1 - 2 * r.2 * s.2, r.1 * s.2 + r.2 * s.1)

private theorem pairElement_reduce (r : Pair) :
    pairElement r - pairElement (reducePair r) ∈ P ^ 6 := by
  have ha : ((r.1 - r.1 % 8 : ℤ) : O) ∈ P ^ 6 :=
    cast_mem_of_two_pow_dvd 3 _ ⟨r.1 / 8, by omega⟩
  have hb : ((r.2 - r.2 % 8 : ℤ) : O) ∈ P ^ 6 :=
    cast_mem_of_two_pow_dvd 3 _ ⟨r.2 / 8, by omega⟩
  convert (P ^ 6).add_mem ha (Ideal.mul_mem_right δ _ hb) using 1
  simp only [pairElement, reducePair, Int.cast_sub]
  ring

private theorem pairElement_mul (r s : Pair) :
    pairElement r * pairElement s - pairElement (mulPair r s) ∈ P ^ 6 := by
  let w : Pair := (r.1 * s.1 - 2 * r.2 * s.2, r.1 * s.2 + r.2 * s.1)
  have hm : pairElement r * pairElement s - pairElement w ∈ P ^ 6 := by
    convert Ideal.mul_mem_left (P ^ 6) ((r.2 : O) * (s.2 : O)) delta_quadratic_mem using 1
    simp only [w, pairElement, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  convert (P ^ 6).add_mem hm (pairElement_reduce w) using 1
  change _ - pairElement (reducePair w) = _
  ring

/-- Uses the exact original row order; results are represented by residues in `[0,8)`. -/
def pairStep (z : Pair) (x : Row) : Pair := mulPair z (rowPair x)

def pairProduct (xs : List Row) : Pair := xs.foldl pairStep (1, 0)

def chunksPair (xss : List (List Row)) : Pair :=
  xss.foldl (fun z xs => xs.foldl pairStep z) (1, 0)

def chunksExponent (xss : List (List Row)) : ℕ :=
  (xss.map fun xs => (xs.map rowExponent).sum).sum

theorem pairProduct_flatten (xss : List (List Row)) :
    pairProduct xss.flatten = chunksPair xss := by
  have aux (z : Pair) : xss.flatten.foldl pairStep z =
      xss.foldl (fun d xs => xs.foldl pairStep d) z := by
    induction xss generalizing z with
    | nil => rfl
    | cons xs xss ih => simp only [List.flatten_cons, List.foldl_append, List.foldl_cons, ih]
  exact aux (1, 0)

theorem exponent_flatten (xss : List (List Row)) :
    (xss.flatten.map rowExponent).sum = chunksExponent xss := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.map_append, List.sum_append, ih, chunksExponent,
      List.map_cons, List.sum_cons]

private theorem pairProduct_congruence_aux (xs : List Row) (z : Pair) :
    pairElement z * (xs.map (fun x => pairElement (rowPair x))).prod -
      pairElement (xs.foldl pairStep z) ∈ P ^ 6 := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    have h₁ := Ideal.mul_mem_right ((xs.map fun y => pairElement (rowPair y)).prod)
      (P ^ 6) (pairElement_mul z (rowPair x))
    have h₂ := ih (pairStep z x)
    convert (P ^ 6).add_mem h₁ h₂ using 1
    unfold pairStep
    ring

private theorem pairProduct_congruence (xs : List Row) :
    (xs.map (fun x => pairElement (rowPair x))).prod - pairElement (pairProduct xs) ∈ P ^ 6 := by
  simpa only [pairProduct, show pairElement (1, 0) = 1 by simp [pairElement], one_mul]
    using pairProduct_congruence_aux xs (1, 0)

private def scaledProduct (xs : List Row) : O :=
  (xs.map fun x => dyadicScale * integralFactor x.1 x.2).prod

private theorem scaledProduct_eq (xs : List Row) :
    scaledProduct xs = dyadicScale ^ xs.length * integralProduct xs := by
  induction xs with
  | nil => simp [scaledProduct, integralProduct]
  | cons x xs ih =>
    simp only [scaledProduct, integralProduct, List.map_cons, List.prod_cons,
      List.length_cons, pow_succ] at ih ⊢
    rw [ih]
    ac_rfl

private theorem pairElement_unit (b : ℤ) :
    ramifiedTwo.intValuation (pairElement (1, b)) = 1 := by
  apply HeightOneSpectrum.intValuation_eq_one_iff.mpr
  intro h
  have hd : (b : O) * δ ∈ P := Ideal.mul_mem_left _ _ delta_mem_ramified
  have h1 : (1 : O) ∈ P := by
    simpa only [pairElement, Int.cast_one, add_sub_cancel_right] using (P).sub_mem h hd
  exact ramifiedTwo.isPrime.ne_top ((Ideal.eq_top_iff_one P).mpr h1)

/-- An actual ramified dyadic square from the total exponent and the checked
quadratic residue of the original factors.  The scaled product is returned to
`integralProduct` by cancelling an even power of a nonzero integer. -/
theorem square_ramified_of_residue (xs : List Row) (half : ℕ) (b : ℤ)
    (hlen : Even xs.length) (hsum : (xs.map rowExponent).sum = 2 * half)
    (hpair : pairProduct xs = mulPair (1, b) (1, b)) :
    IsSquare (algebraMap K28Cubic.K (New.LocField ramifiedTwo)
      (algebraMap O K28Cubic.K (integralProduct xs))) := by
  let rows := xs.map fun x => (dyadicScale * integralFactor x.1 x.2,
    rowExponent x, pairElement (rowPair x))
  have hrows : ∀ q ∈ rows, q.1 - δ ^ q.2.1 * q.2.2 ∈ P ^ (q.2.1 + 5) := by
    intro q hq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
    exact dyadic_row x
  have hp := K28SquareAtPrecision.product_sub_pow_mul_product_mem P δ delta_mem_ramified 5 rows hrows
  simp only [rows, List.map_map, Function.comp_def, hsum] at hp
  change scaledProduct xs - δ ^ (2 * half) * (xs.map (fun x => pairElement (rowPair x))).prod ∈
    P ^ (2 * half + 5) at hp
  let u := pairElement (1, b)
  have hcong : (xs.map (fun x => pairElement (rowPair x))).prod - u * u ∈ P ^ 6 := by
    have h₁ := pairProduct_congruence xs
    rw [hpair] at h₁
    have h₂ := (P ^ 6).neg_mem (pairElement_mul (1, b) (1, b))
    rw [neg_sub] at h₂
    change pairElement (mulPair (1,b) (1,b)) - u * u ∈ P ^ 6 at h₂
    convert (P ^ 6).add_mem h₁ h₂ using 1
    ring
  have hprec : scaledProduct xs - (δ ^ half * u) * (δ ^ half * u) ∈ P ^ (2 * half + 5) := by
    have h₁ : δ ^ (2 * half) * ((xs.map (fun x => pairElement (rowPair x))).prod - u * u) ∈
        P ^ (2 * half + 5) := by
      simpa only [← pow_add] using Ideal.mul_mem_mul (Ideal.pow_mem_pow delta_mem_ramified (2 * half))
        (Ideal.pow_le_pow_right (I := ramifiedTwo.asIdeal) (show 5 ≤ 6 by decide) hcong)
    convert (P ^ (2 * half + 5)).add_mem hp h₁ using 1
    rw [mul_comm 2 half, pow_mul, pow_two]
    ring
  have hroot : ramifiedTwo.intValuation (δ ^ half * u) = exp (-(half : ℤ)) := by
    rw [map_mul, map_pow, intValuation_delta_ramified, pairElement_unit b, mul_one, ← exp_nsmul]
    congr 1
    simp
  have hs := K28SquareAtPrecision.isSquare_of_sub_mul_mem_pow ramifiedTwo 2 half
    intValuation_two_ramified (scaledProduct xs) (δ ^ half * u) hroot hprec
  let f : O →+* New.LocField ramifiedTwo :=
    (algebraMap K28Cubic.K (New.LocField ramifiedTwo)).comp (algebraMap O K28Cubic.K)
  change IsSquare (f (scaledProduct xs)) at hs
  change IsSquare (f (integralProduct xs))
  rw [scaledProduct_eq, map_mul, map_pow] at hs
  have hn : f dyadicScale ≠ 0 := by
    intro h
    apply dyadicScale_ne_zero
    apply RingOfIntegers.coe_injective
    exact (algebraMap K28Cubic.K (New.LocField ramifiedTwo)).injective (by
      simpa only [f, RingHom.comp_apply, map_zero] using h)
  have hs' : IsSquare (f (integralProduct xs) * f dyadicScale ^ xs.length) := by
    simpa only [mul_comm] using hs
  exact IsSquare.of_mul_right (x := f (integralProduct xs))
    (y := f dyadicScale ^ xs.length) (pow_ne_zero _ hn) hs' (hlen.isSquare_pow _)

#print sig square_ramified_of_residue
#print axioms square_ramified_of_residue

end
end Elkies28.RamifiedTwoRepair
