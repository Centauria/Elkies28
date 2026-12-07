import P17Root8
import P17RowProduct

open scoped nonZeroDivisors
open NumberField IsDedekindDomain
open Elkies28.K28KummerWitnessData Elkies28.PositivityScout
open SeventeenCertificate.SimpleRoot8 (basisDen scaledFactor scaledIntegralProduct scaledIntegralProduct_eq)

namespace SeventeenCertificate.Sol

noncomputable section

abbrev O := 𝓞 K28Cubic.K
abbrev Row := ℤ × ℕ
abbrev lift (a : ℤ) : O := a
abbrev loc (w : HeightOneSpectrum O) : O →+* New.LocField w :=
  (algebraMap K28Cubic.K (New.LocField w)).comp (algebraMap O K28Cubic.K)

def rowSum (e : Row → ℕ) (data : List Row) : ℕ := (data.map e).sum

def rowResidue (d : Row → ℤ) (data : List Row) : ZMod 17 :=
  (data.map (fun x => (d x : ZMod 17))).prod

lemma rowSum_flatten (e : Row → ℕ) (chunks : List (List Row)) :
    rowSum e chunks.flatten = (chunks.map (rowSum e)).sum := by
  induction chunks with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons, rowSum, List.map_append,
      List.sum_append] at ih ⊢
    rw [ih]

lemma rowResidue_flatten (d : Row → ℤ) (chunks : List (List Row)) :
    rowResidue d chunks.flatten = (chunks.map (rowResidue d)).prod := by
  induction chunks with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.flatten_cons, List.map_cons, List.prod_cons, rowResidue, List.map_append,
      List.prod_append] at ih ⊢
    rw [ih]

lemma rowLength_flatten (chunks : List (List Row)) :
    chunks.flatten.length = (chunks.map List.length).sum := by
  induction chunks with
  | nil => rfl
  | cons block rest ih =>
    simp only [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, ih]

lemma int_mem_of_dvd (w : HeightOneSpectrum O) (q a : ℤ) (n : ℕ)
    (hq : lift q ∈ w.asIdeal ^ n) (hdvd : q ∣ a) :
    lift a ∈ w.asIdeal ^ n := by
  obtain ⟨b, rfl⟩ := hdvd
  change (↑(q * b) : O) ∈ w.asIdeal ^ n
  rw [Int.cast_mul]
  exact Ideal.mul_mem_right _ _ hq

lemma int_pow_mem_of_dvd (w : HeightOneSpectrum O) (q a : ℤ) (n m : ℕ)
    (hq : lift q ∈ w.asIdeal ^ n) (hdvd : q ^ m ∣ a) :
    lift a ∈ w.asIdeal ^ (n * m) := by
  apply int_mem_of_dvd w (q ^ m) a _ _ hdvd
  change (↑(q ^ m) : O) ∈ w.asIdeal ^ (n * m)
  rw [Int.cast_pow, pow_mul]
  exact Ideal.pow_mem_pow hq m

lemma digits_sub_mem (w : HeightOneSpectrum O) (h17 : (17 : O) ∈ w.asIdeal)
    (digits : List ℤ) (r : ℤ)
    (h : (digits.map (fun x : ℤ => (x : ZMod 17))).prod = (r : ZMod 17)) :
    (digits.map lift).prod - lift r ∈ w.asIdeal := by
  have hmod : (digits.prod : ZMod 17) = (r : ZMod 17) := by
    rw [show (digits.prod : ZMod 17) = (digits.map (fun x : ℤ => (x : ZMod 17))).prod from
      map_list_prod (Int.castRingHom (ZMod 17)) digits, h]
  have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub r digits.prod 17).mp hmod.symm
  have hm := int_mem_of_dvd w 17 (digits.prod - r) 1 (by simpa using h17) hdiv
  simpa only [pow_one, Int.cast_sub, show (digits.prod : O) = (digits.map lift).prod from
    map_list_prod (Int.castRingHom O) digits] using hm

lemma uniformizer_pow_val (w : HeightOneSpectrum O) (p : O)
    (hv : w.intValuation p = WithZero.exp (-1)) (e : ℕ) :
    w.intValuation (p ^ e) = WithZero.exp (-(e : ℤ)) := by
  rw [map_pow, hv, ← WithZero.exp_nsmul]
  congr 1
  simp

/-- Aggregate actual row congruences at a given uniformizer and cancel the square
    of the common scale coming from the exact integral basis transport. -/
theorem integralProduct_square (w : HeightOneSpectrum O) (p : O)
    (hp : p ∈ w.asIdeal) (hp0 : p ≠ 0) (hv : w.intValuation p = WithZero.exp (-1))
    (h2 : (2 : O) ∉ w.asIdeal) (h17 : (17 : O) ∈ w.asIdeal)
    (e : Row → ℕ) (d : Row → ℤ) (data : List Row) (half k : ℕ) (r s : ℤ)
    (hrow : ∀ x ∈ data, scaledFactor x.1 x.2 - p ^ (e x) * lift (d x) ∈ w.asIdeal ^ (e x + 1))
    (he : rowSum e data = 2 * half) (hlen : data.length = 2 * k)
    (hrs : (17 : ℤ) ∣ r * s - 1) (hd : rowResidue d data = ((r * r : ℤ) : ZMod 17)) :
    IsSquare (loc w (integralProduct data)) := by
  have hrsO : lift r * lift s - 1 ∈ w.asIdeal := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, pow_one] using
      int_mem_of_dvd w 17 (r * s - 1) 1 (by simpa using h17) hrs
  have hr : lift r ∉ w.asIdeal := by
    intro h
    have h' := w.asIdeal.sub_mem (w.asIdeal.mul_mem_right (lift s) h) hrsO
    have hone : (1 : O) ∈ w.asIdeal := by simpa using h'
    exact w.isPrime.ne_top (w.asIdeal.eq_top_of_isUnit_mem hone isUnit_one)
  have hr0 : lift r ≠ 0 := by
    intro h
    exact hr (h ▸ Ideal.zero_mem w.asIdeal)
  let xs := data.map (fun x => (scaledFactor x.1 x.2, e x, lift (d x)))
  have hxs : ∀ q ∈ xs, q.1 - p ^ q.2.1 * q.2.2 ∈ w.asIdeal ^ (q.2.1 + 1) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact hrow x hx
  let D := (data.map (fun x => lift (d x))).prod
  have hprod : scaledIntegralProduct data - p ^ (2 * half) * D ∈
      w.asIdeal ^ (2 * half + 1) := by
    have he' : (data.map e).sum = 2 * half := he
    simpa only [xs, scaledIntegralProduct, List.map_map, Function.comp_def, he', D] using
      prod_sub_pow_sum_mul_prod_mem xs hp hxs
  have hdO : D - lift r * lift r ∈ w.asIdeal := by
    simpa only [D, List.map_map, Function.comp_def, Int.cast_mul] using
      digits_sub_mem w h17 (data.map d) (r * r) (by simpa only [rowResidue, List.map_map,
        Function.comp_def] using hd)
  have hcorr : p ^ (2 * half) * (D - lift r * lift r) ∈ w.asIdeal ^ (2 * half + 1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hp _) hdO
  let y := p ^ (2 * half) * (lift r * lift r)
  have hcongr : scaledIntegralProduct data - y ∈ w.asIdeal ^ (1 + 2 * half) := by
    rw [Nat.add_comm]
    have h := Ideal.add_mem _ hprod hcorr
    convert h using 1
    dsimp [y]
    ring
  have hy0 : y ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) (mul_ne_zero hr0 hr0)
  have hyval : w.intValuation y = WithZero.exp (-((2 * half : ℕ) : ℤ)) := by
    dsimp [y]
    rw [map_mul, map_mul, uniformizer_pow_val w p hv, w.intValuation_eq_one_iff.mpr hr]
    simp
  have hs0 := isSquare_algebraMap_div_of_mem_pow_of_exact_intValuation w h2
    (scaledIntegralProduct data) y 1 (2 * half) (by decide) hy0 hyval hcongr
  have hs1 : IsSquare (loc w y) := by
    refine ⟨loc w (p ^ half * lift r), ?_⟩
    simp only [y, map_mul, map_pow, two_mul, pow_add]
    ring
  have hy0' : loc w y ≠ 0 :=
    (map_ne_zero_iff (loc w) ((algebraMap K28Cubic.K (New.LocField w)).injective.comp
      (IsFractionRing.injective O K28Cubic.K))).mpr hy0
  have hs : IsSquare (loc w (scaledIntegralProduct data)) := by
    simpa only [loc, ← RingHom.comp_apply, map_div₀, div_mul_cancel₀ _ hy0'] using hs0.mul hs1
  rw [scaledIntegralProduct_eq, hlen, map_mul, map_pow] at hs
  let M := loc w (lift basisDen)
  have hM : M ≠ 0 := by norm_num [M, loc, basisDen, Elkies28.ValuationCompleteness.Delta17.transportD]
  have hsM : IsSquare (M ^ (2 * k)) := ⟨M ^ k, by rw [two_mul, pow_add]⟩
  apply IsSquare.of_mul_right (pow_ne_zero _ hM) _ hsM
  rw [mul_comm] at hs
  exact hs

#print axioms integralProduct_square

end
end SeventeenCertificate.Sol
