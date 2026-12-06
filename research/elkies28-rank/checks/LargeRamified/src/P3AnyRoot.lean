import K28EvennessPrime3Root0
import K28EvennessPrime3Root1
import NormalizedSquare
import ListProductIdealCongruence
import K28KummerWitnessData

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module
open New

namespace Elkies28.P3LocalSquares

noncomputable section

open Elkies28.K28KummerWitnessData Elkies28.K28Evenness Elkies28.K28PrimeThree Elkies28.K28HenselBridge

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

structure RootInterface where
  v : HeightOneSpectrum (𝓞 K28Cubic.K)
  base : ℤ
  lies : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})
  ramification : v.asIdeal.ramificationIdx ℤ = 1
  theta_mem : theta - algebraMap ℤ (𝓞 K28Cubic.K) base ∈ v.asIdeal
  derivative_not_mem (r : ℤ) : ¬(3 : ℤ) ∣ K28Cubic.h.derivative.eval r →
    aeval (algebraMap ℤ (𝓞 K28Cubic.K) r) K28Cubic.h.derivative ∉ v.asIdeal
  integralFactor_eq_linear (a : ℤ) (n : ℕ) :
    integralFactor a n =
      algebraMap ℤ (𝓞 K28Cubic.K) (a * K28Cubic.c1 - ((n : ℤ) + 1) * K28Cubic.k) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((n : ℤ) + 1)) * theta

lemma h_eval_arith (r : ℤ) : K28Cubic.h.eval r =
    r ^ 3 + K28Cubic.cubA * r + K28Cubic.cubC := by
  simp [K28Cubic.h]

lemma h_derivative_eval_arith (r : ℤ) : K28Cubic.h.derivative.eval r =
    3 * r ^ 2 + K28Cubic.cubA := by
  simp [K28Cubic.h, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_pow]

structure Row where
  a : ℤ
  n : ℕ
  r : ℤ
  q : ℤ
  e : ℕ
  d : ℤ
  depth : ℕ

def Row.Valid (S : RootInterface) (x : Row) : Prop :=
  (3 : ℤ) ∣ x.r - S.base ∧
  (3 : ℤ) ^ x.depth ∣ x.r ^ 3 + K28Cubic.cubA * x.r + K28Cubic.cubC ∧
  x.e + 1 ≤ x.depth ∧
  ¬(3 : ℤ) ∣ 3 * x.r ^ 2 + K28Cubic.cubA ∧
  x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * (K28Cubic.k + x.r) =
    3 ^ x.e * x.d + 3 ^ (x.e + 1) * x.q

instance (S : RootInterface) (x : Row) : Decidable (x.Valid S) := by
  unfold Row.Valid
  infer_instance

/-- One affine factor differs from its normalized residue digit in a prescribed
power of the selected root prime. -/
theorem row_mem (S : RootInterface) (x : Row) (hx : x.Valid S) :
    integralFactor x.a x.n - (3 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) ∈
      S.v.asIdeal ^ (x.e + 1) := by
  letI : S.v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := S.lies
  rcases hx with ⟨hr, hN, heN, hder, hF⟩
  have hθN := Elkies28.K28HenselBridge.k28_theta_sub_mem_pow_of_int_pow_dvd
    S.v 3 x.r S.base x.depth S.ramification S.theta_mem
    (S.derivative_not_mem x.r (by rw [h_derivative_eval_arith]; exact hder)) hr
    (by rw [h_eval_arith]; exact hN)
  have hθ : theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r ∈
      S.v.asIdeal ^ (x.e + 1) := Ideal.pow_le_pow_right heN hθN
  have hp : (3 : 𝓞 K28Cubic.K) ∈ S.v.asIdeal :=
    Elkies28.PositivityScout.p_mem_of_liesOver_ramification_one S.v 3 inferInstance S.ramification
  have hpow : ((3 : 𝓞 K28Cubic.K) ^ (x.e + 1)) * (x.q : 𝓞 K28Cubic.K) ∈
      S.v.asIdeal ^ (x.e + 1) :=
    Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp (x.e + 1))
  have hmul : algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
      (theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) ∈ S.v.asIdeal ^ (x.e + 1) :=
    Ideal.mul_mem_left _ _ hθ
  have hsum := Ideal.add_mem (S.v.asIdeal ^ (x.e + 1)) hpow hmul
  have hi : x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k +
      (-((x.n : ℤ) + 1)) * x.r - 3 ^ x.e * x.d = 3 ^ (x.e + 1) * x.q := by
    calc
      _ = (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * (K28Cubic.k + x.r)) - 3 ^ x.e * x.d := by ring
      _ = 3 ^ (x.e + 1) * x.q := by rw [hF]; ring
  rw [S.integralFactor_eq_linear]
  have heq :
      algebraMap ℤ (𝓞 K28Cubic.K) (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) * theta -
          (3 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) =
        (3 : 𝓞 K28Cubic.K) ^ (x.e + 1) * (x.q : 𝓞 K28Cubic.K) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
            (theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
    calc
      algebraMap ℤ (𝓞 K28Cubic.K) (x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) * theta -
          (3 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K) =
        ((x.a * K28Cubic.c1 - ((x.n : ℤ) + 1) * K28Cubic.k +
          (-((x.n : ℤ) + 1)) * x.r - 3 ^ x.e * x.d : ℤ) : 𝓞 K28Cubic.K) +
          algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
            (theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
        simp only [map_add, map_sub, map_mul, algebraMap_int_eq, eq_intCast,
          Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
        ring
      _ = (3 : 𝓞 K28Cubic.K) ^ (x.e + 1) * (x.q : 𝓞 K28Cubic.K) +
            algebraMap ℤ (𝓞 K28Cubic.K) (-((x.n : ℤ) + 1)) *
              (theta - algebraMap ℤ (𝓞 K28Cubic.K) x.r) := by
        congr 1
        exact_mod_cast hi
  rw [heq]
  exact hsum

/-- At these three unramified rational primes, 3 belongs to the place while
2 does not; hence an even power normalisation gives a local square. -/
theorem not_two_mem (S : RootInterface) : (2 : 𝓞 K28Cubic.K) ∉ S.v.asIdeal := by
  letI : S.v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := S.lies
  intro h2
  have hp : (3 : 𝓞 K28Cubic.K) ∈ S.v.asIdeal :=
    Elkies28.PositivityScout.p_mem_of_liesOver_ramification_one S.v 3 inferInstance S.ramification
  have hone : (1 : 𝓞 K28Cubic.K) ∈ S.v.asIdeal := by
    have h := S.v.asIdeal.sub_mem hp h2
    norm_num at h ⊢
    exact h
  exact S.v.isPrime.ne_top ((Ideal.eq_top_iff_one S.v.asIdeal).2 hone)

/-- Only the total product residue and total even exponent are used; no
individual factor is claimed to be a local square. -/
theorem isSquare_integralProduct_of_rows (S : RootInterface) (rows : List Row) (half : ℕ)
    (hvalid : ∀ x ∈ rows, x.Valid S)
    (hd : (rows.map (fun x => (x.d : 𝓞 K28Cubic.K))).prod = 1)
    (hE : (rows.map (fun x => x.e)).sum = 2 * half) :
    IsSquare (algebraMap K28Cubic.K (New.LocField S.v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (rows.map (fun x => (x.a, x.n)))))) := by
  letI : S.v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := S.lies
  let f : Row → 𝓞 K28Cubic.K := fun x => integralFactor x.a x.n
  let g : Row → 𝓞 K28Cubic.K := fun x => (3 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K)
  let e : Row → ℕ := fun x => x.e
  let L := rows.map (fun x => (f x, g x, e x))
  have hp : (3 : 𝓞 K28Cubic.K) ∈ S.v.asIdeal :=
    Elkies28.PositivityScout.p_mem_of_liesOver_ramification_one S.v 3 inferInstance S.ramification
  have hg : ∀ x ∈ rows, g x ∈ S.v.asIdeal ^ e x := by
    intro x _
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp x.e)
  have hd' : ∀ x ∈ rows, f x - g x ∈ S.v.asIdeal ^ (e x + 1) := by
    intro x hx
    exact row_mem S x (hvalid x hx)
  have hf : ∀ x ∈ rows, f x ∈ S.v.asIdeal ^ e x := by
    intro x hx
    have h := Ideal.add_mem (S.v.asIdeal ^ x.e) (hg x hx)
      (Ideal.pow_le_pow_right (Nat.le_succ x.e) (hd' x hx))
    convert h using 1 <;> dsimp [f, g] <;> ring
  have hc := Elkies28.PositivityScout.list_prod_sub_prod_mem_pow_add_one S.v.asIdeal L
    (by simpa [L] using hf) (by simpa [L] using hg) (by simpa [L] using hd')
  have hpow : ∀ l : List Row, (l.map g).prod =
      (3 : 𝓞 K28Cubic.K) ^ (l.map e).sum *
        (l.map (fun x => (x.d : 𝓞 K28Cubic.K))).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
      dsimp [g, e]
      ring
  simp only [L, List.map_map, Function.comp_def] at hc
  have hnorm : integralProduct (rows.map (fun x => (x.a, x.n))) -
      (3 : 𝓞 K28Cubic.K) ^ (2 * half) ∈ S.v.asIdeal ^ (2 * half + 1) := by
    rw [← hE]
    simpa only [integralProduct, List.map_map, Function.comp_def, hpow, hd, mul_one,
      f, g, e] using hc
  exact Elkies28.PositivityScout.isSquare_algebraMap_of_prime_pow_normalized S.v 3 (not_two_mem S)
    S.lies S.ramification _ half hnorm

lemma map_sum_flatten (f : Row → ℕ) (chunks : List (List Row)) :
    (chunks.flatten.map f).sum = (chunks.map (fun rows => (rows.map f).sum)).sum := by
  induction chunks with
  | nil => rfl
  | cons rows rest ih => simp only [List.flatten_cons, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, Function.comp_def, ih]

lemma map_prod_flatten (f : Row → ℤ) (chunks : List (List Row)) :
    (chunks.flatten.map f).prod = (chunks.map (fun rows => (rows.map f).prod)).prod := by
  induction chunks with
  | nil => rfl
  | cons rows rest ih => simp only [List.flatten_cons, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons, Function.comp_def, ih]

lemma map_flatten (f : Row → ℤ × ℕ) (chunks : List (List Row)) :
    chunks.flatten.map f = (chunks.map (fun rows => rows.map f)).flatten := by
  induction chunks with
  | nil => rfl
  | cons rows rest ih => simp [ih]

lemma double_map_flatten (f : Row → ℤ × ℕ) (groups : List (List (List Row))) :
    groups.flatten.flatten.map f = (groups.map (fun group => group.flatten.map f)).flatten := by
  induction groups with
  | nil => rfl
  | cons group rest ih => simp [map_flatten, ih]

lemma double_map_flatten_eq_flatten_flatten
    (groups : List (List (List Row))) (source : List (List (List (ℤ × ℕ))))
    (h : groups.map (fun group => group.flatten.map (fun x => (x.a, x.n))) =
      source.map List.flatten) :
    groups.flatten.flatten.map (fun x => (x.a, x.n)) = source.flatten.flatten := by
  rw [double_map_flatten, h, List.flatten_flatten]

/-- Apply the local row certificates to grouped finite products. -/
theorem isSquare_integralProduct_of_groups (S : RootInterface)
    (groups : List (List (List Row)))
    (h : ∀ group ∈ groups, IsSquare (algebraMap K28Cubic.K (New.LocField S.v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (group.flatten.map (fun x => (x.a, x.n))))))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField S.v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (groups.flatten.flatten.map (fun x => (x.a, x.n)))))) := by
  induction groups with
  | nil => simp [integralProduct]
  | cons group rest ih =>
    rw [List.flatten_cons, List.flatten_append, List.map_append, integralProduct,
      List.map_append, List.prod_append, map_mul, map_mul]
    exact (h group (by simp)).mul (ih (fun g hg' => h g (by simp [hg'])))

noncomputable def root0Interface : RootInterface where
  v := Prime3Root0.v
  base := 0
  lies := by
    let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod Prime3Root0.exponent_not_dvd).symm
      ⟨Prime3Root0.q.map (Int.castRingHom (ZMod 3)), Prime3Root0.q_mem⟩
    exact P.2.2
  ramification := Prime3Root0.v_ramification
  theta_mem := Prime3Root0.theta_sub_nine_mem
  derivative_not_mem := Prime3Root0.derivative_not_mem
  integralFactor_eq_linear := Prime3Root0.integralFactor_eq_linear

noncomputable def root1Interface : RootInterface where
  v := Prime3Root1.v
  base := 1
  lies := by
    let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod Prime3Root1.exponent_not_dvd).symm
      ⟨Prime3Root1.q.map (Int.castRingHom (ZMod 3)), Prime3Root1.q_mem⟩
    exact P.2.2
  ramification := Prime3Root1.v_ramification
  theta_mem := Prime3Root1.theta_sub_nine_mem
  derivative_not_mem := Prime3Root1.derivative_not_mem
  integralFactor_eq_linear := Prime3Root1.integralFactor_eq_linear

end

end Elkies28.P3LocalSquares
