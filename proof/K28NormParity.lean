import K28LinearFactorNorm
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
A finite norm-parity checker for the K28 relation data. A row is checked against
its whole absolute norm, not just the divisibility by the reported factors.
A label `(m,r)` need not assert primality of `m`: for any rational prime `p`
dividing `m`, the linear relation has the residue label `r` modulo `p`. This
allows the same verification to handle every rational prime uniformly.
-/

namespace Elkies28.K28NormParity

open K28LinearFactorNorm

abbrev Key := ℕ × ℕ
abbrev Term := Key × ℕ

structure Row where
  data : ℤ × ℕ
  smallPart : ℕ
  terms : List Term

/-- The nine rational primes underlying `smallKPlaces`. -/
def smallBase : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 48463

/-- The remaining rational primes at which the monogenic reduction can fail. -/
def largeBase : ℕ := 20650099 *
  376018840263193489397987439236873583997122096511452343225772113000611087671413 *
  315574902691581877528345013999136728634663121

def coefficient (data : ℤ × ℕ) : ℤ :=
  data.1 * K28Cubic.c1 - ((data.2 : ℤ) + 1) * K28Cubic.k

def scalar (data : ℤ × ℕ) : ℤ := (data.2 : ℤ) + 1

def rowNorm (data : ℤ × ℕ) : ℕ := factorNorm data.1 data.2

def normTerms (xs : List Term) : ℕ := (xs.map fun t => t.1.1 ^ t.2).prod

def termTest (data : ℤ × ℕ) (t : Term) : Bool :=
  decide (t.1.1 ≠ 0 ∧ (t.1.1 : ℤ) ∣ coefficient data - scalar data * (t.1.2 : ℤ))

def rowTest (r : Row) : Bool :=
  decide (r.smallPart ≠ 0 ∧ r.smallPart ∣ smallBase ^ 128 ∧
    rowNorm r.data = r.smallPart * normTerms r.terms ∧
    (rowNorm r.data).Coprime largeBase ∧ r.data.2 ≤ 4) &&
    r.terms.all (termTest r.data)

theorem rowTest_spec {r : Row} (ok : rowTest r = true) :
    (r.smallPart ≠ 0 ∧ r.smallPart ∣ smallBase ^ 128 ∧
      rowNorm r.data = r.smallPart * normTerms r.terms ∧
      (rowNorm r.data).Coprime largeBase ∧ r.data.2 ≤ 4) ∧
    ∀ t ∈ r.terms, t.1.1 ≠ 0 ∧
      (t.1.1 : ℤ) ∣ coefficient r.data - scalar r.data * (t.1.2 : ℤ) := by
  simpa only [rowTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, termTest] using ok

/-- Odd exponents are the only ones needed in the stream of parity keys. -/
def oddKeys (xs : List Term) : List Key :=
  xs.filterMap (fun t => if t.2 % 2 = 1 then some t.1 else none)

def rowKeys (rs : List Row) : List Key := rs.flatMap (fun r => oddKeys r.terms)

def keyLE (a b : Key) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Delete adjacent pairs of an identical key. The soundness of deletion does
not require the stream to be sorted. Sorting only makes it more effective. -/
def cancelPairs : List Key → List Key
  | a :: b :: xs => if a = b then cancelPairs xs else a :: cancelPairs (b :: xs)
  | xs => xs

def normalize (xs : List Key) : List Key := cancelPairs (xs.mergeSort keyLE)

def weightSum {α : Type*} (w : α → ZMod 2) (xs : List α) : ZMod 2 := (xs.map w).sum

@[simp] theorem weightSum_nil {α : Type*} (w : α → ZMod 2) : weightSum w [] = 0 := rfl

@[simp] theorem weightSum_cons {α : Type*} (w : α → ZMod 2) (x : α) (xs : List α) :
    weightSum w (x :: xs) = w x + weightSum w xs := rfl

@[simp] theorem weightSum_append {α : Type*} (w : α → ZMod 2) (xs ys : List α) :
    weightSum w (xs ++ ys) = weightSum w xs + weightSum w ys := by
  simp [weightSum]

private lemma add_self_modTwo (a : ZMod 2) : a + a = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h, zero_mul]

private lemma weightSum_cancelPairs (w : Key → ZMod 2) (xs : List Key) :
    weightSum w (cancelPairs xs) = weightSum w xs := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b xs ih ih' =>
    simp only [cancelPairs, weightSum_cons]
    split
    · rename_i e
      rw [ih, e, ← add_assoc, add_self_modTwo, zero_add]
    · rw [weightSum_cons, ih', weightSum_cons]

/-- Reducing any chunk or merging any two parity streams preserves the result
for every interpretation of a key as a `ZMod 2` contribution. -/
theorem weightSum_normalize (w : Key → ZMod 2) (xs : List Key) :
    weightSum w (normalize xs) = weightSum w xs := by
  rw [normalize, weightSum_cancelPairs]
  exact ((List.mergeSort_perm xs keyLE).map w).sum_eq

theorem weightSum_of_normalize_eq (w : Key → ZMod 2) {xs ys : List Key}
    (e : normalize xs = ys) : weightSum w ys = weightSum w xs := by
  rw [← e, weightSum_normalize]

theorem weightSum_oddKeys (w : Key → ZMod 2) (xs : List Term) :
    weightSum w (oddKeys xs) = weightSum (fun t : Term => (t.2 : ZMod 2) * w t.1) xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have hcast : (t.2 : ZMod 2) = ((t.2 % 2 : ℕ) : ZMod 2) := by simp
    simp only [oddKeys, List.filterMap_cons, weightSum_cons] at ih ⊢
    by_cases h : t.2 % 2 = 1
    · simp [h, hcast, ih]
    · have hz : t.2 % 2 = 0 := by omega
      simp [hcast, hz, ih]

section RationalPrime

variable (p : ℕ) [Fact p.Prime]

/-- The scalar evaluation for a key. The selector is the actual root test when
instantiated at a specific K28 prime; it is not assumed computable. -/
noncomputable def keyWeight (hit : ℕ → Prop) [DecidablePred hit] (k : Key) : ZMod 2 :=
  if hit k.2 then (multiplicity p k.1 : ZMod 2) else 0

private theorem normTerms_ne_zero (xs : List Term) (h : ∀ t ∈ xs, t.1.1 ≠ 0) :
    normTerms xs ≠ 0 := by
  induction xs with
  | nil => simp [normTerms]
  | cons t xs ih =>
    change t.1.1 ^ t.2 * normTerms xs ≠ 0
    exact mul_ne_zero (pow_ne_zero _ (h t (by simp))) (ih (by aesop))

private theorem weightSum_multiplicity (xs : List Term) (h : ∀ t ∈ xs, t.1.1 ≠ 0) :
    weightSum (fun t : Term => (t.2 : ZMod 2) * (multiplicity p t.1.1 : ZMod 2)) xs =
      (multiplicity p (normTerms xs) : ZMod 2) := by
  induction xs with
  | nil => simp [normTerms]
  | cons t xs ih =>
    have h₁ := h t (by simp)
    have h₂ : ∀ y ∈ xs, y.1.1 ≠ 0 := by aesop
    change _ = (multiplicity p (t.1.1 ^ t.2 * normTerms xs) : ZMod 2)
    rw [weightSum_cons, Nat.multiplicity_mul (pow_ne_zero _ h₁) (normTerms_ne_zero xs h₂),
      Nat.multiplicity_pow, Nat.cast_add, Nat.cast_mul, ← ih h₂]

/-- Soundness for a whole checked row. `corresponds` says that for `p | m`, the
actual membership test is the root test against the label `r` of `(m,r)`.
This statement does not assume `m` prime or a list of the primes above `p`. -/
theorem row_sound (hit : ℕ → Prop) [DecidablePred hit] (active : Prop) [Decidable active]
    (r : Row) (ok : rowTest r = true) (hp : ¬p ∣ smallBase)
    (corresponds : ∀ t ∈ r.terms, p ∣ t.1.1 → (active ↔ hit t.1.2)) :
    weightSum (keyWeight p hit) (oddKeys r.terms) =
      if active then (multiplicity p (rowNorm r.data) : ZMod 2) else 0 := by
  obtain ⟨⟨hs0, hs, hn, _, _⟩, ht⟩ := rowTest_spec ok
  have hnt : ∀ t ∈ r.terms, t.1.1 ≠ 0 := fun t hm => (ht t hm).1
  have hsp : ¬p ∣ r.smallPart := fun hd => hp ((Fact.out : p.Prime).dvd_of_dvd_pow (hd.trans hs))
  have hnorm : multiplicity p (rowNorm r.data) = multiplicity p (normTerms r.terms) := by
    rw [hn, Nat.multiplicity_mul hs0 (normTerms_ne_zero _ hnt),
      multiplicity_eq_zero_of_not_dvd hsp, zero_add]
  rw [weightSum_oddKeys, hnorm]
  have hkeys : ∀ t ∈ r.terms, keyWeight p hit t.1 =
      if active then (multiplicity p t.1.1 : ZMod 2) else 0 := by
    intro t hm
    by_cases hd : p ∣ t.1.1
    · simp only [keyWeight, corresponds t hm hd]
    · simp [keyWeight, multiplicity_eq_zero_of_not_dvd hd]
  simp only [weightSum]
  rw [List.map_congr_left (fun t ht => by rw [hkeys t ht])]
  by_cases hact : active
  · simp only [if_pos hact]
    exact weightSum_multiplicity p r.terms hnt
  · simp [hact]

/-- Lift row soundness to a stream, using only the actual prime's membership
and the interpretation of its non-small rational residue labels. -/
theorem rows_sound (hit : ℕ → Prop) [DecidablePred hit]
    (active : (ℤ × ℕ) → Prop) [DecidablePred active] (rs : List Row)
    (ok : rs.all rowTest = true) (hp : ¬p ∣ smallBase)
    (corresponds : ∀ r ∈ rs, ∀ t ∈ r.terms, p ∣ t.1.1 → (active r.data ↔ hit t.1.2)) :
    weightSum (keyWeight p hit) (rowKeys rs) =
      weightSum (fun r => if active r then (multiplicity p (rowNorm r) : ZMod 2) else 0)
        (rs.map Row.data) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [rowKeys, List.flatMap_cons, weightSum_append, List.map_cons, weightSum_cons]
    rw [row_sound p hit (active r.data) r ok.1 hp (corresponds r (by simp))]
    have htail := ih ok.2 (fun s hs t ht hd => corresponds s (List.mem_cons_of_mem _ hs) t ht hd)
    exact congrArg (_ + ·) htail

end RationalPrime

#print sig rowTest_spec
#print axioms rowTest_spec
#print sig rows_sound
#print axioms rows_sound
#print axioms weightSum_normalize

end Elkies28.K28NormParity
