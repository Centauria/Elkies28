import Mathlib.Tactic.Primality.Lucas

namespace Elkies28.PrattCompact

open Mathlib.Tactic.Primality

/-- A recursive Lucas (Pratt) certificate.  The third component of each factor
certifies primality of the prime base in the first component. -/
structure Cert where
  p : ℕ
  root : ℕ
  factors : List (ℕ × ℕ × Cert)

/-- The factorization expected by Mathlib's Lucas checker. -/
def factorization (c : Cert) : List (ℕ × ℕ) :=
  c.factors.map fun f => (f.1, f.2.1)

/-- Lucas test with Lean's kernel-reducible modular exponentiation. -/
def lucasCheckFast (p a : ℕ) (f : List (ℕ × ℕ)) : Bool :=
  p % 2 == 1 && Nat.powMod a ((p - 1) / 2) p == p - 1 &&
    f.all (fun q => q.1 == 2 || Nat.powMod a ((p - 1) / q.1) p != 1) &&
    (f.map fun q => q.1 ^ q.2).prod == p - 1

@[simp] theorem lucasCheckFast_eq (p a : ℕ) (f : List (ℕ × ℕ)) :
    lucasCheckFast p a f = lucasCheck p a f := by
  simp only [lucasCheckFast, lucasCheck, ← powMod_eq_natPowMod]

/-- Kernel-executable recursive validation, with a uniform recursion bound. -/
def validFuel : ℕ → Cert → Bool
  | 0, _ => false
  | fuel + 1, c =>
    if c.p = 2 then c.factors.isEmpty
    else lucasCheckFast c.p c.root (factorization c) &&
      c.factors.all (fun f => validFuel fuel f.2.2 && f.2.2.p == f.1)

/-- A validated Pratt certificate proves primality. -/
theorem prime_of_validFuel {fuel : ℕ} {c : Cert} (h : validFuel fuel c = true) : c.p.Prime := by
  induction fuel generalizing c with
  | zero => simp [validFuel] at h
  | succ fuel ih =>
    by_cases hp : c.p = 2
    · rw [hp]
      exact Nat.prime_two
    · simp only [validFuel, hp, if_false, Bool.and_eq_true, List.all_eq_true,
        beq_iff_eq] at h
      obtain ⟨hcheck, hrest⟩ := h
      apply prime_of_lucasCheck (p := c.p) (a := c.root)
        (factorization := factorization c) ?_ (by
        rw [← lucasCheckFast_eq]
        exact hcheck)
      intro f hf
      rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
      have hv := (hrest g hg).1
      have heq := (hrest g hg).2
      have hp' := ih hv
      rw [heq] at hp'
      exact hp'

/-- The Pratt certificate format used for the retained primes. -/
def valid (c : Cert) : Bool := validFuel 32 c

theorem prime_of_valid {c : Cert} (h : valid c = true) : c.p.Prime :=
  prime_of_validFuel h

/-- A small independent check of the certificate format. -/
def cert97 : Cert := ⟨97, 5, [(2, 5, ⟨2, 0, []⟩), (3, 1,
  ⟨3, 2, [(2, 1, ⟨2, 0, []⟩)]⟩)]⟩

example : valid cert97 = true := by decide
example : Nat.Prime 97 := prime_of_valid (c := cert97) (by decide)

#print axioms Elkies28.PrattCompact.prime_of_valid
#print axioms Elkies28.PrattCompact.prime_of_validFuel

end Elkies28.PrattCompact
