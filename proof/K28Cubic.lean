/-
# The K28 cubic field: a real `NumberField` for the Elkies28 Brumer--Kramer input

The Brumer--Kramer / KSW bound for the 2-Selmer group of the Elkies rank-28 curve
is stated through the 2-torsion `Cl(K)[2]` of the class group of a specific number
field `K = K28`.  Downstream Lean work (`OMA.Gap.classTorsionRank2 K`, the
`92638`-column relation matrix) needs that `K` as an actual `NumberField`, not as a
free type variable hidden inside a data structure.

This file builds it from the integral certificate in
`research/elkies28-rank/checks/FullMatrix` (replay `CheckFullRelations.gp`, whose
field is `nfinit([h,P])`, `h = x^3 + A*x + C`), namely

* `h = X^3 + A*X + C` with `A, C` the explicit integers `cubA`, `cubC` below,
* the raw non-monic model `f = c1*X^3 + c2*X^2 + c3*X + c4` (`c1` is the index),
* the linear change of variables `alpha = -(beta + k)/c1`, `3*k = c2`,
  with the exact clearing-denominators identity
  `c1^3 * f(-(T+k)/c1) = -c1 * h(T)`.

What is *proved here* (no `sorry`, no new axiom, no `native_decide`):

1. `h` is irreducible over `ℤ` (reduction mod `23`, `h mod 23 = X^3 + X + 12` has
   no root) and hence over `ℚ`;
2. `K := AdjoinRoot hQ` is a `Field` and a `NumberField` with `finrank ℚ K = 3`;
3. `classTorsionRank2 K` is instantiated (definitionally the one in
   `checks/UpperGapInterface.lean`);
4. the numerical identities `3*k = c2`, `Cubic.discr f = Dfield` and
   `Cubic.discr h = c1^2 * Dfield` (so `disc(h)` is the square of the index times
   the field discriminant certified by PARI);
5. the exact model-translation identity and its root-level form.

What is *not* proved here (see `REPORT.md`): `Dfield` really is `disc(𝓞 K)`
(the index is `c1`, certified in PARI by `nfinit([h,P]).disc`), and the
arithmetic identification of `K` with the field appearing in the Brumer--Kramer
specialisation for the pinned curve `elkies28`.  Both are recorded as open
inputs, not asserted.
-/
import Mathlib

open Polynomial

namespace K28Cubic

/-! ## 1. The integral data of the certificate -/

/-- `c1`: the index `[𝓞_K : ℤ[β]]`, i.e. the content of the raw model `f`. -/
def c1 : ℤ := 64023127168000
/-- `c2`: the `X^2` coefficient of the raw model `f`. -/
def c2 : ℤ := 10309553525987840512490787747
/-- `c3`: the `X` coefficient of the raw model `f`. -/
def c3 : ℤ := -3858878002265332645698861066081585182608
/-- `c4`: the constant coefficient of the raw model `f`. -/
def c4 : ℤ := -69043295714402138353376748510210837676894689434302674
/-- `k`: the translation parameter, `α = -(β + k)/c1`, with `3*k = c2`. -/
def k : ℤ := 3436517841995946837496929249
/-- `A`: the `X` coefficient of the monic model `h = X^3 + A*X + C`. -/
def cubA : ℤ := -35676022072134269484503481261046298223875964999429256003
/-- `C`: the constant coefficient of the monic model `h = X^3 + A*X + C`. -/
def cubC : ℤ := -81734190921553911625559669772737848345984148653181341176726216553622238508296306498
/-- `Dfield`: the discriminant of `K28`, as certified by PARI (`nfinit([h,P]).disc`). -/
def Dfield : ℤ :=
  306857685279835483763547906751169295699723521438004940739313592138718590279183628405386093894635252000652937961768347407095588228329388184

/-- The monic KSW model `h(T) = T^3 + A*T + C` over `ℤ`. -/
noncomputable def h : ℤ[X] := X ^ 3 + C cubA * X + C cubC

/-- The raw Elkies/KSW model `f(x) = c1*x^3 + c2*x^2 + c3*x + c4` over `ℤ`. -/
noncomputable def f : ℤ[X] := C c1 * X ^ 3 + C c2 * X ^ 2 + C c3 * X + C c4

/-- The `Cubic` record of the monic model, matching `disc3(1,0,A,C)` of the certificate. -/
def cubH : Cubic ℤ := ⟨1, 0, cubA, cubC⟩

/-- The `Cubic` record of the raw model, matching `disc3(c1,c2,c3,c4)` of the certificate. -/
def cubF : Cubic ℤ := ⟨c1, c2, c3, c4⟩

/-! ## 2. `h` is irreducible -/

/-- The reduction of `h` modulo `23`. -/
theorem h_map23 :
    h.map (Int.castRingHom (ZMod 23)) = (X ^ 3 + X + C (12 : ZMod 23) : (ZMod 23)[X]) := by
  simp only [h, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  rw [show Int.castRingHom (ZMod 23) cubA = 1 from by decide,
    show Int.castRingHom (ZMod 23) cubC = 12 from by decide]
  simp

instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

theorem h_monic : h.Monic := by
  simp only [h, cubA, cubC]; monicity!

theorem h23_monic : ((X ^ 3 + X + C (12 : ZMod 23) : (ZMod 23)[X])).Monic := by monicity!

/-- `X^3 + X + 12` has no root in `𝔽_23` (a finite check over the 23 elements). -/
theorem h23_no_root :
    ∀ x : ZMod 23, ¬ (X ^ 3 + X + C (12 : ZMod 23) : (ZMod 23)[X]).IsRoot x := by
  intro x hx
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
  revert hx; revert x; decide

theorem h23_irreducible : Irreducible (h.map (Int.castRingHom (ZMod 23))) := by
  rw [h_map23]
  have hd : ((X ^ 3 + X + C (12 : ZMod 23) : (ZMod 23)[X])).natDegree = 3 := by compute_degree!
  refine (Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three h23_monic ?_ ?_).mpr ?_
  · norm_num [hd]
  · norm_num [hd]
  · rw [Multiset.eq_zero_iff_forall_notMem]
    intro r hr
    rw [mem_roots h23_monic.ne_zero] at hr
    exact h23_no_root r hr

/-- `h` is irreducible over `ℤ` (monic, so irreducibility of its mod-`23` reduction lifts). -/
theorem h_irreducible_int : Irreducible h := by
  have : (nilradical ℤ).IsPrime := by
    rw [nilradical_eq_zero ℤ]
    exact Ideal.isPrime_bot
  haveI := this
  exact Polynomial.Monic.irreducible_of_irreducible_map_of_isPrime_nilradical
    (Int.castRingHom (ZMod 23)) h h_monic h23_irreducible

/-- The monic model over `ℚ`. -/
noncomputable def hQ : ℚ[X] := h.map (algebraMap ℤ ℚ)

theorem hQ_monic : hQ.Monic := h_monic.map _

/-- `h` is irreducible over `ℚ`. -/
theorem hQ_irreducible : Irreducible hQ :=
  (h_monic.irreducible_iff_irreducible_map_fraction_map).mp h_irreducible_int

theorem hQ_ne_zero : hQ ≠ 0 := hQ_monic.ne_zero

theorem hQ_natDegree : hQ.natDegree = 3 := by
  rw [hQ, h_monic.natDegree_map]
  simp only [h, cubA, cubC]
  compute_degree!

/-! ## 3. The field `K28` -/

instance : Fact (Irreducible hQ) := ⟨hQ_irreducible⟩

/-- **The K28 field**: `ℚ` adjoined a root of the monic KSW model `h(T) = T^3 + A*T + C`. -/
abbrev K : Type := AdjoinRoot hQ

instance : FiniteDimensional ℚ K := (AdjoinRoot.powerBasis hQ_ne_zero).finite

/-- `K28` is a degree-`3` number field. -/
theorem finrank_K : Module.finrank ℚ K = 3 := by
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis hQ_ne_zero),
    AdjoinRoot.powerBasis_dim hQ_ne_zero, hQ_natDegree]

instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis hQ_ne_zero).finite

/-! ## 3b. `K` is a genuine root field: it is generated by a root of `h` -/

/-- `K` is generated over `ℚ` by the image of `X`, i.e. by a root of `h`. -/
theorem adjoin_root_eq_top : Algebra.adjoin ℚ ({AdjoinRoot.root hQ} : Set K) = ⊤ :=
  AdjoinRoot.adjoinRoot_eq_top

/-- The minimal polynomial of that root is exactly `h`. -/
theorem minpoly_root : minpoly ℚ (AdjoinRoot.root hQ) = hQ := by
  rw [← AdjoinRoot.powerBasis_gen hQ_ne_zero]
  exact AdjoinRoot.minpoly_powerBasis_gen_of_monic hQ_monic

/-- That root is a root of `h`. -/
theorem eval₂_root_eq_zero : hQ.eval₂ (algebraMap ℚ K) (AdjoinRoot.root hQ) = 0 :=
  AdjoinRoot.eval₂_root hQ

/-! ## 4. Class-group interface: `classTorsionRank2`

Same definition as `OMA.Gap.classTorsionRank2` in `checks/UpperGapInterface.lean`
(same body, so the two are definitionally equal), applied here at the concrete
field `K`. -/

open NumberField in
/-- `g` of the Brumer--Kramer argument: `dim_{𝔽₂} Cl(𝓞 L)[2]`. -/
noncomputable def classTorsionRank2 (L : Type*) [Field L] [NumberField L] : ℕ :=
  letI : Module (ZMod 2)
      (AddSubgroup.torsionBy (Additive (ClassGroup (RingOfIntegers L))) 2) :=
    AddSubgroup.torsionBy.zmodModule
  Module.finrank (ZMod 2)
    (AddSubgroup.torsionBy (Additive (ClassGroup (RingOfIntegers L))) 2)

/-- The class-group quantity the KSW/relation-matrix bound is about, at the real `K28`. -/
noncomputable def g28 : ℕ := classTorsionRank2 K

/-! ## 5. The numerical certificate identities -/

/-- `3*k = c2`, the relation making the translated model monic. -/
theorem three_k : 3 * k = c2 := by
  simp only [k, c2]; norm_num

/-- The discriminant of the raw model equals the certified field discriminant. -/
theorem discr_f : cubF.discr = Dfield := by
  simp only [Cubic.discr, cubF, c1, c2, c3, c4, Dfield]; norm_num

/-- The discriminant of the monic model is `c1^2 * disc(K)`: the index is `c1`. -/
theorem discr_h : cubH.discr = c1 ^ 2 * Dfield := by
  simp only [Cubic.discr, cubH, cubA, cubC, c1, Dfield]
  norm_num

/-- `c1` is nonzero (the index is a genuine positive integer). -/
theorem c1_ne_zero : c1 ≠ 0 := by norm_num [c1]

theorem c1_pos : 0 < c1 := by norm_num [c1]

/-! ## 6. The exact model-translation identity -/

/-- The monic model `cubH.toPoly` is `h`. -/
theorem cubH_toPoly : cubH.toPoly = h := by
  simp [Cubic.toPoly, cubH, h]

/--
**Clearing-denominators identity** of the KSW model translation, pointwise in an
arbitrary characteristic-zero field: `c1^3 * f(-(t+k)/c1) = -c1 * h(t)`, where
`f(x) = c1*x^3 + c2*x^2 + c3*x + c4` and `h(t) = t^3 + A*t + C`.
-/
theorem clearing_eval {F : Type*} [Field F] [CharZero F] (t : F) :
    (c1 : F) ^ 3 * ((c1 : F) * (-(t + k) / c1) ^ 3 + (c2 : F) * (-(t + k) / c1) ^ 2
        + (c3 : F) * (-(t + k) / c1) + (c4 : F))
      = -(c1 : F) * (t ^ 3 + (cubA : F) * t + (cubC : F)) := by
  have hc1 : (c1 : F) ≠ 0 := by
    simp only [c1]; norm_num
  simp only [c1, c2, c3, c4, k, cubA, cubC]
  push_cast
  field_simp
  ring

/--
Root translation: a root of the monic model `h` gives a root of the raw model `f`
through `α = -(β+k)/c1`.  This is the exact content of the PARI step
`nfisisom(f,h)` in `CheckFullRelations.gp`; nothing here asserts that either
polynomial is the minimal polynomial of anything, nor that the two fields are
identified with the curve-side field of the Brumer--Kramer specialisation.
-/
theorem root_transfer {F : Type*} [Field F] [CharZero F] {t : F}
    (ht : t ^ 3 + (cubA : F) * t + (cubC : F) = 0) :
    (c1 : F) * (-(t + k) / c1) ^ 3 + (c2 : F) * (-(t + k) / c1) ^ 2
      + (c3 : F) * (-(t + k) / c1) + (c4 : F) = 0 := by
  have hc1 : (c1 : F) ≠ 0 := by
    simp only [c1]; norm_num
  have hmain := clearing_eval (F := F) t
  rw [ht, mul_zero] at hmain
  exact (mul_eq_zero.mp hmain).resolve_left (pow_ne_zero 3 hc1)

/-! ## 7. `h` has three distinct real roots (the analytic side of "totally real")

The five explicit comparison points below bracket the three roots of `h`; each
sign is a finite exact-arithmetic check (the margins at `-34*10^26`, where the
local maximum sits, are about `10^80`, so exact integers matter). -/

/-- The real cubic `h`. -/
noncomputable def hR : ℝ[X] := X ^ 3 + C (cubA : ℝ) * X + C (cubC : ℝ)

theorem hR_continuous : Continuous fun x : ℝ => hR.eval x := hR.continuous

/-- `h(-10^30) < 0`. -/
theorem hR_eval_neg_p1 : hR.eval (-(10 : ℝ) ^ 30) < 0 := by
  simp only [hR, cubA, cubC]; norm_num

/-- `h(-34*10^26) > 0` (the local maximum of `h` is positive). -/
theorem hR_eval_pos_p2 : 0 < hR.eval (-(34 * (10 : ℝ) ^ 26)) := by
  simp only [hR, cubA, cubC]; norm_num

/-- `h(-1) < 0`. -/
theorem hR_eval_neg_p3 : hR.eval (-1) < 0 := by
  simp only [hR, cubA, cubC]; norm_num

/-- `h(0) < 0`. -/
theorem hR_eval_neg_p4 : hR.eval 0 < 0 := by
  simp only [hR, cubA, cubC]; norm_num

/-- `h(10^30) > 0`. -/
theorem hR_eval_pos_p5 : 0 < hR.eval ((10 : ℝ) ^ 30) := by
  simp only [hR, cubA, cubC]; norm_num

/-- A sign change of `h` on an interval produces a root strictly inside it. -/
theorem exists_root_of_sign_change {a b : ℝ} (hab : a < b) (h : hR.eval a * hR.eval b < 0) :
    ∃ r : ℝ, a < r ∧ r < b ∧ hR.eval r = 0 := by
  have hcont : ContinuousOn (fun x : ℝ => hR.eval x) (Set.uIcc a b) :=
    hR_continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Set.uIcc (hR.eval a) (hR.eval b) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨le_of_lt h2, le_of_lt h1⟩
    · exact Or.inl ⟨le_of_lt h1, le_of_lt h2⟩
  obtain ⟨r, hr, hrz⟩ := intermediate_value_uIcc hcont hmem
  rw [Set.uIcc_of_le (le_of_lt hab), Set.mem_Icc] at hr
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, hrz⟩
  · rintro rfl
    simp only at hrz
    rw [hrz] at h
    exact absurd h (by simp)
  · rintro rfl
    simp only at hrz
    rw [hrz] at h
    exact absurd h (by simp)

/-- **`h` has three distinct real roots**, in the intervals
`(-10^30, -34*10^26)`, `(-34*10^26, -1)` and `(0, 10^30)`. -/
theorem hR_three_roots :
    ∃ r1 r2 r3 : ℝ, r1 < r2 ∧ r2 < r3 ∧ hR.eval r1 = 0 ∧ hR.eval r2 = 0 ∧
      hR.eval r3 = 0 := by
  obtain ⟨r1, h1a, h1b, h1z⟩ := exists_root_of_sign_change
    (a := -(10 : ℝ) ^ 30) (b := -(34 * (10 : ℝ) ^ 26)) (by norm_num)
    (mul_neg_of_neg_of_pos hR_eval_neg_p1 hR_eval_pos_p2)
  obtain ⟨r2, h2a, h2b, h2z⟩ := exists_root_of_sign_change
    (a := -(34 * (10 : ℝ) ^ 26)) (b := -1) (by norm_num)
    (by nlinarith [hR_eval_pos_p2, hR_eval_neg_p3])
  obtain ⟨r3, h3a, h3b, h3z⟩ := exists_root_of_sign_change
    (a := (0 : ℝ)) (b := (10 : ℝ) ^ 30) (by norm_num)
    (mul_neg_of_neg_of_pos hR_eval_neg_p4 hR_eval_pos_p5)
  refine ⟨r1, r2, r3, by linarith, by linarith, h1z, h2z, h3z⟩

/-- The class group of `𝓞 K28` is finite (Mathlib's `NumberField` finiteness result),
so `g28` is the `𝔽₂`-dimension of a genuine finite `2`-torsion subgroup. -/
theorem finite_classGroup : Finite (ClassGroup (NumberField.RingOfIntegers K)) :=
  inferInstance

end K28Cubic
