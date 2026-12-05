/-
# `Elkies28.Transcript` — kernel-checked XOR-transcript rank certificates

`RankCert2.lean` proves that a family of *row-space* witnesses with distinct leading
positions bounds `M.rank` from below.  This file closes the implementation gap that
`report.md` had left open: it supplies the bridge from literal `Nat` bitmasks (the form in
which an elimination transcript is generated) to those leading-position hypotheses, and it
packages the whole format as one theorem so that a concrete instance is discharged by
`decide` on GMP `Nat` arithmetic.

Data of a transcript over `s` steps:
* `pmask : Fin P → ℕ`  — bitmasks of the payload rows that occur as sources,
* `cmasks : Fin s → ℕ` — bitmask of each certified (eliminated) vector,
* `src : Fin s → Fin P` — the payload row each step starts from,
* `ops : Fin s → List (Fin s)` — earlier steps XORed in (all indices strictly smaller),
* `π : Fin s → ℕ` — the declared leading column.

`rank_ge_of_transcript` says: if every `cmasks i` is the XOR of `pmask (src i)` with the
vectors of `ops i`, if every `cmasks i` has all bits below `π i` clear and bit `π i` set, and
if the `π i` are distinct, then `s ≤ M.rank` for every matrix `M` containing the payload rows.

Nothing here is a claim about `rank_elkies28`; the instance file
`checks/PayloadTranscript.lean` kernel-checks this format on the real payload.
-/
import Mathlib
import RankCert2

namespace Elkies28.Transcript

open Submodule
open Elkies28.RankCert2

/-- A bitmask read as a `GF(2)`-vector. -/
def maskVec (n : ℕ) (m : ℕ) : Fin n → ZMod 2 := fun j => if m.testBit j.val then 1 else 0

/-- Reading a bitmask is additive under XOR. -/
theorem maskVec_add (n a b : ℕ) :
    maskVec n (a ^^^ b) = maskVec n a + maskVec n b := by
  funext j
  simp only [maskVec, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit j.val <;> cases b.testBit j.val <;> decide

/-- The empty mask is the zero vector. -/
@[simp] theorem maskVec_zero (n : ℕ) : maskVec n 0 = 0 := by
  funext j
  simp [maskVec]

/-- Every bit below `t` is set in `2 ^ t - 1`. -/
theorem testBit_two_pow_sub_one : ∀ (t j : ℕ), j < t → (2 ^ t - 1).testBit j = true
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | t + 1, j, h => by
    have hbit : 2 ^ (t + 1) - 1 = Nat.bit true (2 ^ t - 1) := by
      have hp : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      show 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1
      rw [Nat.pow_succ]
      omega
    rw [hbit]
    cases j with
    | zero => rw [Nat.testBit_bit_zero]
    | succ j =>
      rw [Nat.testBit_bit_succ]
      exact testBit_two_pow_sub_one t j (by omega)

/-- **The bit-lead bridge.**  If the bits of `m` below `π` are all clear (checked as one
`Nat` AND with `2 ^ π - 1`) then `m` vanishes strictly before column `π`. -/
theorem testBit_eq_false_of_land_eq_zero {m t : ℕ} (h : m &&& (2 ^ t - 1) = 0) {j : ℕ}
    (hj : j < t) : m.testBit j = false := by
  have h2 : (m &&& (2 ^ t - 1)).testBit j = false := by rw [h]; simp
  rw [Nat.testBit_land, testBit_two_pow_sub_one t j hj] at h2
  simpa using h2

/-- XOR-ing a list of masks away from a starting mask. -/
theorem maskVec_foldl {ι : Type*} (n : ℕ) (f : ι → ℕ) (l : List ι) (a : ℕ) :
    maskVec n (l.foldl (fun acc j => acc ^^^ f j) a)
      = maskVec n a + (l.map fun j => maskVec n (f j)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, maskVec_add,
      add_assoc]

/-- A list-sum of vectors of a submodule lies in it. -/
theorem sum_mem_of_forall_mem {n : ℕ} {S : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {l : List (Fin n → ZMod 2)} (h : ∀ v ∈ l, v ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => simpa using S.zero_mem
  | cons x xs ih =>
    rw [List.sum_cons]
    exact S.add_mem (h x (by simp)) (ih (fun v hv => h v (by simp [hv])))

/-- **Soundness of the transcript format.**  A transcript whose steps are XOR-records of
payload rows in the row space of `M`, with distinct declared leading columns, gives
`s ≤ M.rank`. -/
theorem rank_ge_of_transcript {m n s P : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (pmask : Fin P → ℕ) (cmasks : Fin s → ℕ) (src : Fin s → Fin P) (ops : Fin s → List (Fin s))
    (π : Fin s → ℕ)
    (hprev : ∀ i : Fin s, ∀ j ∈ ops i, j.val < i.val)
    (heq : ∀ i : Fin s,
      cmasks i = pmask (src i) ^^^ (ops i).foldl (fun a j => a ^^^ cmasks j) 0)
    (hpm : ∀ k : Fin P, maskVec n (pmask k) ∈ Submodule.span (ZMod 2) (Set.range M.row))
    (hlead0 : ∀ i : Fin s, cmasks i &&& (2 ^ π i - 1) = 0)
    (hlead1 : ∀ i : Fin s, (cmasks i).testBit (π i) = true)
    (hlt : ∀ i : Fin s, π i < n)
    (hinj : ∀ i j : Fin s, π i = π j → i = j) : s ≤ M.rank := by
  classical
  have key : ∀ k : ℕ, ∀ (hk : k < s), maskVec n (cmasks ⟨k, hk⟩)
      ∈ Submodule.span (ZMod 2) (Set.range M.row) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rw [heq ⟨k, hk⟩]
      simp only [maskVec_add, maskVec_foldl, maskVec_zero, zero_add]
      refine Submodule.add_mem _ (hpm (src ⟨k, hk⟩)) (sum_mem_of_forall_mem ?_)
      intro v hv
      rw [List.mem_map] at hv
      obtain ⟨j, hj, rfl⟩ := hv
      exact ih j.val (hprev ⟨k, hk⟩ j hj) j.isLt
  refine rank_ge_of_witness_cert M (fun i : Fin s => maskVec n (cmasks i))
    (fun i : Fin s => ⟨π i, hlt i⟩) (fun i => key i.val i.isLt) ?_ ?_ ?_
  · intro i j hij
    exact hinj i j (by simpa using congrArg Fin.val hij)
  · intro i j hj
    simp only [maskVec]
    rw [testBit_eq_false_of_land_eq_zero (hlead0 i) hj]
    simp
  · intro i
    simp only [maskVec]
    rw [hlead1 i]
    simp

end Elkies28.Transcript
