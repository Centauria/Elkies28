import RouteE.Cert.Core

/-!
# Assembly glue for the Route E3 per-prime coverage certificates

Each generated chunk module under `RouteE.Cert` proves `PrimeCover p` for a
small list of primes and packages them as `Covered chunkPrimes`.  Block and
final assembly modules only combine these lists with `covered_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Elkies28.RouteE.Cert

open Elkies28.RouteE

/-- A list of primes all of whose prime-norm height-one primes are covered by
the 92,638 retained ordinary classes. -/
def Covered (l : List ℕ) : Prop := ∀ p ∈ l, PrimeCover p

theorem covered_nil : Covered [] := by
  intro p hp
  exact (List.not_mem_nil hp).elim

theorem covered_single (p : ℕ) (h : PrimeCover p) : Covered [p] := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst q
  exact h

theorem covered_append {l₁ l₂ : List ℕ} (h₁ : Covered l₁) (h₂ : Covered l₂) :
    Covered (l₁ ++ l₂) := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact h₁ p h
  · exact h₂ p h

theorem covered_concat {l : List (List ℕ)} (h : ∀ x ∈ l, Covered x) :
    Covered l.flatten := by
  induction l with
  | nil => exact covered_nil
  | cons x xs ih =>
    simp only [List.flatten_cons]
    exact covered_append (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

end Elkies28.RouteE.Cert
