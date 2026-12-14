import Mathlib.Tactic

/-!
# Verified prime-sieve block checker

`checkBlockAux n ds ps` checks, for a block of consecutive integers starting at `n`:

* `ds` has one entry per integer `m = n + i` of the block:
  * `0` means `m` is claimed prime (and `ps` must list exactly these `m`);
  * `1` means `m ≤ 1`;
  * `d ≥ 2` means `d` is a proper divisor of `m`.
* `ps` is the list of primes of the block in increasing order.

The soundness theorem `checkBlockAux_sound` says: if the checker accepts, then
every prime `m = lo + i` in the block is a member of `ps`.  Together with a
partition of `[0, N)` into blocks and the explicit list of block primes this
gives a kernel-checked enumeration of all primes below `N`.
-/

namespace RouteE.Coverage

/-- Checker for one block of the prime sieve. -/
def checkBlockAux (n : ℕ) : List ℕ → List ℕ → Bool
  | [], ps => ps.isEmpty
  | d :: ds, ps =>
      match d with
      | 0 => match ps with
             | p :: ps' => decide (p = n) && checkBlockAux (n + 1) ds ps'
             | [] => false
      | 1 => decide (n ≤ 1) && checkBlockAux (n + 1) ds ps
      | d + 2 => decide (d + 2 < n) && decide (n % (d + 2) = 0) &&
          checkBlockAux (n + 1) ds ps

/-- `ps` is a suffix of `ps0`. -/
def SuffixOf (ps ps0 : List ℕ) : Prop := ∃ pre, ps0 = pre ++ ps

/-- An integer `m` is accounted for by a block with prime list `ps` if it is `≤ 1`,
has an explicit proper divisor, or is a listed prime. -/
def Good (ps : List ℕ) (m : ℕ) : Prop :=
  m ≤ 1 ∨ (∃ d, 1 < d ∧ d < m ∧ d ∣ m) ∨ m ∈ ps

theorem good_of_prime {ps : List ℕ} {m : ℕ} (h : Good ps m) (hp : m.Prime) : m ∈ ps := by
  rcases h with h1 | ⟨d, hd1, hdm, hdiv⟩ | hmem
  · have := hp.two_le; omega
  · rcases hp.eq_one_or_self_of_dvd d hdiv with rfl | rfl <;> omega
  · exact hmem

theorem checkBlockAux_sound_aux (ds : List ℕ) :
    ∀ (n : ℕ) (ps ps0 : List ℕ), SuffixOf ps ps0 →
      checkBlockAux n ds ps = true →
      ∀ i, i < ds.length → Good ps0 (n + i) := by
  induction ds with
  | nil =>
      intro n ps ps0 _ h i hi
      simp at hi
  | cons d ds ih =>
      intro n ps ps0 hsuf h i hi
      rcases d with _ | _ | d
      · cases ps with
        | nil => simp [checkBlockAux] at h
        | cons p ps' =>
            simp only [checkBlockAux, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨hp, hrest⟩ := h
            rcases hsuf with ⟨pre, rfl⟩
            cases i with
            | zero =>
                simp only [Nat.add_zero, Good]
                exact Or.inr (Or.inr (List.mem_append.mpr (Or.inr (by simp [hp]))))
            | succ k =>
                have hk : k < ds.length := by simpa using hi
                have := ih (n + 1) ps' (pre ++ p :: ps') ⟨pre ++ [p], by simp⟩ hrest k hk
                have heq : n + (k + 1) = n + 1 + k := by omega
                rw [heq]; exact this
      · simp only [checkBlockAux, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hn1, hrest⟩ := h
        rcases hsuf with ⟨pre, rfl⟩
        cases i with
        | zero =>
            simp only [Nat.add_zero, Good]
            exact Or.inl hn1
        | succ k =>
            have hk : k < ds.length := by simpa using hi
            have := ih (n + 1) ps (pre ++ ps) ⟨pre, rfl⟩ hrest k hk
            have heq : n + (k + 1) = n + 1 + k := by omega
            rw [heq]; exact this
      · simp only [checkBlockAux, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hlt, hmod⟩, hrest⟩ := h
        rcases hsuf with ⟨pre, rfl⟩
        cases i with
        | zero =>
            simp only [Nat.add_zero, Good]
            exact Or.inr (Or.inl ⟨d + 2, by omega, hlt, Nat.dvd_of_mod_eq_zero hmod⟩)
        | succ k =>
            have hk : k < ds.length := by simpa using hi
            have := ih (n + 1) ps (pre ++ ps) ⟨pre, rfl⟩ hrest k hk
            have heq : n + (k + 1) = n + 1 + k := by omega
            rw [heq]; exact this

/-- Soundness of the block checker: every prime in the block is listed in `ps`. -/
theorem checkBlockAux_sound (lo : ℕ) (ds ps : List ℕ)
    (h : checkBlockAux lo ds ps = true) :
    ∀ i, i < ds.length → (lo + i).Prime → lo + i ∈ ps := by
  intro i hi hp
  exact good_of_prime (checkBlockAux_sound_aux ds lo ps ps ⟨[], by simp⟩ h i hi) hp

end RouteE.Coverage
