import P3RowCertificate
import ListProductIdealCongruence

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module
noncomputable section
namespace Elkies28.PositivityScout

open Elkies28.K28KummerWitnessData Elkies28.K28Evenness.Prime3Root2 Elkies28.K28PrimeThree Elkies28.ParityCertificate Elkies28.K28HenselBridge

lemma v_liesOver_explicit : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 3)), q_mem⟩
  change P.1.LiesOver _
  exact P.2.2

theorem p3_not_two_mem : (2 : 𝓞 K28Cubic.K) ∉ v.asIdeal := by
  intro h2
  have hp : (3 : 𝓞 K28Cubic.K) ∈ v.asIdeal :=
    p_mem_of_liesOver_ramification_one v 3 v_liesOver_explicit v_ramification
  have hone : (1 : 𝓞 K28Cubic.K) ∈ v.asIdeal := by
    have h := v.asIdeal.sub_mem hp h2
    norm_num at h ⊢
    exact h
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one v.asIdeal).2 hone)

scoped infixl:75 " ⟶𝓞 " => algebraMap (𝓞 K28Cubic.K) K28Cubic.K

/-- A complete list of certified residue digits and an even total exponent
produce the actual normalized-unit square at the explicit root-2 prime. -/
theorem isSquare_integralProduct_of_p3Rows (rows : List P3Row) (half : ℕ)
    (hvalid : ∀ x ∈ rows, x.Valid)
    (hd : (rows.map (fun x => (x.d : 𝓞 K28Cubic.K))).prod = 1)
    (hE : (rows.map (fun x => x.e)).sum = 2 * half) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (rows.map (fun x => (x.a, x.n)))))) := by
  let f : P3Row → 𝓞 K28Cubic.K := fun x => integralFactor x.a x.n
  let g : P3Row → 𝓞 K28Cubic.K := fun x => (3 : 𝓞 K28Cubic.K) ^ x.e * (x.d : 𝓞 K28Cubic.K)

  let e : P3Row → ℕ := fun x => x.e
  let L := rows.map (fun x => (f x, g x, e x))
  have hp : (3 : 𝓞 K28Cubic.K) ∈ v.asIdeal :=
    p_mem_of_liesOver_ramification_one v 3 v_liesOver_explicit v_ramification
  have hg : ∀ x ∈ rows, g x ∈ v.asIdeal ^ e x := by
    intro x _
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp x.e)
  have hd' : ∀ x ∈ rows, f x - g x ∈ v.asIdeal ^ (e x + 1) := by
    intro x hx
    exact p3Row_mem x (hvalid x hx)
  have hf : ∀ x ∈ rows, f x ∈ v.asIdeal ^ e x := by
    intro x hx
    have h := Ideal.add_mem (v.asIdeal ^ x.e) (hg x hx)
      ( Ideal.pow_le_pow_right (Nat.le_succ x.e) (hd' x hx))
    convert h using 1 <;> dsimp [f, g] <;> ring
  have hc := list_prod_sub_prod_mem_pow_add_one v.asIdeal L
    (by simpa [L] using hf) (by simpa [L] using hg) (by simpa [L] using hd')
  have hpow : ∀ l : List P3Row, (l.map g).prod =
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
      (3 : 𝓞 K28Cubic.K) ^ (2 * half) ∈ v.asIdeal ^ (2 * half + 1) := by
    rw [← hE]
    simpa only [integralProduct, List.map_map, Function.comp_def, hpow, hd, mul_one,
      f, g, e] using hc
  exact isSquare_algebraMap_of_prime_pow_normalized v 3 p3_not_two_mem
    v_liesOver_explicit v_ramification _ half hnorm

lemma isSquare_integralProduct_of_p3Row_chunks (chunks : List (List P3Row))
    (h : ∀ rows ∈ chunks, IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (rows.map (fun x => (x.a, x.n))))))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (chunks.flatten.map (fun x => (x.a, x.n)))))) := by
  induction chunks with
  | nil => simp [integralProduct]
  | cons rows rest ih =>
    rw [List.flatten_cons, List.map_append, integralProduct, List.map_append, List.prod_append,
      map_mul, map_mul]
    exact (h rows (by simp)).mul (ih (fun rr hr => h rr (by simp [hr])))

lemma isSquare_integralProduct_of_p3Row_groups (groups : List (List (List P3Row)))
    (h : ∀ group ∈ groups, IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (group.flatten.map (fun x => (x.a, x.n))))))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (groups.flatten.flatten.map (fun x => (x.a, x.n)))))) := by
  induction groups with
  | nil => simp [integralProduct]
  | cons group rest ih =>
    rw [List.flatten_cons, List.flatten_append, List.map_append, integralProduct, List.map_append, List.prod_append,
      map_mul, map_mul]
    exact (h group (by simp)).mul (ih (fun rr hr => h rr (by simp [hr])))

lemma p3Row_map_sum_flatten (f : P3Row → ℕ) (chunks : List (List P3Row)) :
    (chunks.flatten.map f).sum = (chunks.map (fun rows => (rows.map f).sum)).sum := by
  induction chunks with
  | nil => rfl
  | cons rows rest ih => simp only [List.flatten_cons, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, Function.comp_def, ih]

lemma p3Row_map_prod_flatten (f : P3Row → ℤ) (chunks : List (List P3Row)) :
    (chunks.flatten.map f).prod = (chunks.map (fun rows => (rows.map f).prod)).prod := by
  induction chunks with
  | nil => rfl
  | cons rows rest ih => simp only [List.flatten_cons, List.map_append, List.prod_append,
    List.map_cons, List.prod_cons, Function.comp_def, ih]

lemma p3Row_map_flatten (f : P3Row → ℤ × ℕ) (chunks : List (List P3Row)) :
    chunks.flatten.map f = (chunks.map (fun rows => rows.map f)).flatten := by
  induction chunks with
  | nil => rfl
  | cons rows rest ih => simp [ih]

lemma p3Row_double_map_flatten (f : P3Row → ℤ × ℕ)
    (groups : List (List (List P3Row))) :
    groups.flatten.flatten.map f = (groups.map (fun group => group.flatten.map f)).flatten := by
  induction groups with
  | nil => rfl
  | cons group rest ih => simp [p3Row_map_flatten, ih]

end Elkies28.PositivityScout
