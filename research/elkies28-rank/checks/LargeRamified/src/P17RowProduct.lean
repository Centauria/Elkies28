import P17RowCertificate
import P17AggregateSquare

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module

namespace SeventeenCertificate.SimpleRoot8

noncomputable section

open Elkies28.K28KummerWitnessData SeventeenCertificate.HenselBridge
open Elkies28.PositivityScout

local instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩
local instance : v.asIdeal.LiesOver (Ideal.span {((17 : ℕ) : ℤ)}) := by
  simpa using (inferInstance : v.asIdeal.LiesOver (Ideal.span {(17 : ℤ)}))

/-- A modular product certificate becomes an ideal membership without ever
forming the corresponding enormous integer product. -/
lemma p17_digit_prod_sub_mem (rows : List P17Row) (r : ℤ)
    (hmod : (rows.map (fun x => (x.d : ZMod 17))).prod = (r : ZMod 17)) :
    (rows.map (fun x => (x.d : 𝓞 K28Cubic.K))).prod -
      algebraMap ℤ (𝓞 K28Cubic.K) r ∈ v.asIdeal := by
  have hZcast : ∀ rows : List P17Row,
      (((rows.map (fun x => x.d)).prod : ℤ) : ZMod 17) =
        (rows.map (fun x => (x.d : ZMod 17))).prod := by
    intro rows
    induction rows with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.prod_cons, Int.cast_mul, ih]
  have hZ : (((rows.map (fun x => x.d)).prod : ℤ) : ZMod 17) = (r : ZMod 17) :=
    (hZcast rows).trans hmod
  have hdiv : (17 : ℤ) ∣ (rows.map (fun x => x.d)).prod - r :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub r ((rows.map (fun x => x.d)).prod) 17).mp hZ.symm
  have hm := int_mem ((rows.map (fun x => x.d)).prod - r) hdiv
  simpa only [map_sub, map_list_prod, List.map_map, Function.comp_def,
    algebraMap_int_eq, eq_intCast] using hm

/-- Aggregate finite Hensel rows, a modular residue square, and an even total
exponent into a square of the actual scaled integral product. -/
theorem isSquare_scaledIntegralProduct_of_p17Rows_residue
    (rows : List P17Row) (half : ℕ) (r s : ℤ)
    (hrs : (17 : ℤ) ∣ r * s - 1)
    (hmod : (rows.map (fun x => (x.d : ZMod 17))).prod = ((r * r : ℤ) : ZMod 17))
    (hvalid : ∀ x ∈ rows, x.Valid)
    (hE : (rows.map (fun x => x.e)).sum = 2 * half) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (scaledIntegralProduct (rows.map (fun x => (x.a, x.n)))))) := by
  have hrow : ∀ x ∈ rows.map (fun x => (scaledFactor x.a x.n, x.e, (x.d : 𝓞 K28Cubic.K))),
      x.1 - (17 : 𝓞 K28Cubic.K) ^ x.2.1 * x.2.2 ∈ v.asIdeal ^ (x.2.1 + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact p17Row_mem y (hvalid y hy)
  have hs := isSquare_algebraMap_prod_of_row_certificates_residue
    v 17 two_not_mem inferInstance ramification_one
    (rows.map (fun x => (scaledFactor x.a x.n, x.e, (x.d : 𝓞 K28Cubic.K))))
    half (algebraMap ℤ (𝓞 K28Cubic.K) r) (algebraMap ℤ (𝓞 K28Cubic.K) s)
    (by
      have hm := int_mem (r * s - 1) hrs
      simpa only [map_sub, map_mul, map_one, algebraMap_int_eq, eq_intCast] using hm)
    (by simpa only [List.map_map, Function.comp_def] using hE)
    (by simpa only [List.map_map, Function.comp_def, ← map_mul] using
      p17_digit_prod_sub_mem rows (r * r) hmod)
    hrow
  simpa only [scaledIntegralProduct, List.map_map, Function.comp_def] using hs

/-- Cancel the certified nonzero square unit `basisDen^length`. -/
theorem isSquare_integralProduct_of_p17Rows_residue
    (rows : List P17Row) (half : ℕ) (r s : ℤ)
    (hrs : (17 : ℤ) ∣ r * s - 1)
    (hmod : (rows.map (fun x => (x.d : ZMod 17))).prod = ((r * r : ℤ) : ZMod 17))
    (hvalid : ∀ x ∈ rows, x.Valid)
    (hE : (rows.map (fun x => x.e)).sum = 2 * half)
    (hlen : ∃ k, k + k = (rows.map (fun x => (x.a, x.n))).length) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (rows.map (fun x => (x.a, x.n)))))) := by
  have hs := isSquare_scaledIntegralProduct_of_p17Rows_residue rows half r s hrs hmod hvalid hE
  rw [scaledIntegralProduct_eq] at hs
  simp only [map_mul, map_pow] at hs
  let d := algebraMap K28Cubic.K (New.LocField v)
    (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (algebraMap ℤ (𝓞 K28Cubic.K) basisDen))
  have hd0 : d ≠ 0 := by
    dsimp [d]
    norm_num [basisDen, Elkies28.ValuationCompleteness.Delta17.transportD]
  apply IsSquare.of_mul_right (y := d ^ (rows.map (fun x => (x.a, x.n))).length)
    (pow_ne_zero _ hd0) ?_ (by
      obtain ⟨k, hk⟩ := hlen
      refine ⟨d ^ k, ?_⟩
      rw [← hk, pow_add])
  simpa only [d, mul_comm] using hs

lemma isSquare_integralProduct_of_p17Row_chunks (chunks : List (List P17Row))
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

lemma isSquare_integralProduct_of_p17Row_groups (groups : List (List (List P17Row)))
    (h : ∀ group ∈ groups, IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (group.flatten.map (fun x => (x.a, x.n))))))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K
        (integralProduct (groups.flatten.flatten.map (fun x => (x.a, x.n)))))) := by
  induction groups with
  | nil => simp [integralProduct]
  | cons group rest ih =>
    rw [List.flatten_cons, List.flatten_append, List.map_append, integralProduct,
      List.map_append, List.prod_append, map_mul, map_mul]
    exact (h group (by simp)).mul (ih (fun rr hr => h rr (by simp [hr])))

lemma p17Row_map_flatten (f : P17Row → ℤ × ℕ) (chunks : List (List P17Row)) :
    chunks.flatten.map f = (chunks.map (fun rows => rows.map f)).flatten := by
  induction chunks with
  | nil => rfl
  | cons rows rest ih => simp only [List.flatten_cons, List.map_append, List.map_cons, ih]

lemma p17Row_double_map_flatten (f : P17Row → ℤ × ℕ) (groups : List (List (List P17Row))) :
    groups.flatten.flatten.map f = (groups.map (fun g => g.flatten.map f)).flatten := by
  induction groups with
  | nil => rfl
  | cons group rest ih => simp only [List.flatten_cons, List.flatten_append,
      List.map_append, List.map_cons, ih]

lemma p17_flatten_map_flatten {α : Type} (groups : List (List (List α))) :
    (groups.map (fun group => group.flatten)).flatten = groups.flatten.flatten := by
  induction groups with
  | nil => rfl
  | cons group rest ih => simp only [List.map_cons, List.flatten_cons,
      List.flatten_append, ih]
