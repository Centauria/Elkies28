import Mathlib.FieldTheory.Finite.Basic
import K28Audit.AxiomCheck

/-!
# Root-product certificates over a finite prime field

This is the polynomial part of retained-prime coverage.  The polynomial `h`
does not occur as a modulus in a new quotient type: a divisibility identity is
evaluated directly at a root.  The theorem deliberately stops at membership in
the candidate root list; transport to a genuine prime ideal and then to a
retained column is a separate obligation.
-/

open Polynomial

namespace Elkies28.RouteE

noncomputable section

/-- The product of distinct-candidate linear factors.  Repetitions are harmless
for this root-membership interface, although coverage certificates should use
each root only once. -/
def rootProduct {p : ℕ} : List (ZMod p) → Polynomial (ZMod p)
  | [] => 1
  | t :: ts => (X - C t) * rootProduct ts

@[simp] theorem eval_rootProduct {p : ℕ} [Fact p.Prime]
    (ts : List (ZMod p)) (x : ZMod p) :
    eval x (rootProduct ts) = 0 ↔ x ∈ ts := by
  induction ts with
  | nil => simp [rootProduct]
  | cons t ts ih =>
      simp [rootProduct, ih, sub_eq_zero, eq_comm]

/-- Evaluate a root-exhaustion congruence at any root of `h`. -/
theorem eval_rootProduct_eq_zero_of_certificate {p : ℕ} [Fact p.Prime]
    (h R U : Polynomial (ZMod p)) (x : ZMod p)
    (hx : eval x h = 0)
    (hcertificate : h ∣ R - U * (X ^ p - X)) :
    eval x R = 0 := by
  obtain ⟨V, hV⟩ := hcertificate
  have heval := congrArg (eval x) hV
  simpa [hx, ZMod.pow_card] using heval

/-- A valid congruence exhausts all roots by the explicitly retained list. -/
theorem mem_roots_of_certificate {p : ℕ} [Fact p.Prime]
    (h U : Polynomial (ZMod p)) (ts : List (ZMod p)) (x : ZMod p)
    (hx : eval x h = 0)
    (hcertificate : h ∣ rootProduct ts - U * (X ^ p - X)) :
    x ∈ ts := by
  exact (eval_rootProduct ts x).mp
    (eval_rootProduct_eq_zero_of_certificate h (rootProduct ts) U x hx hcertificate)

assert_axioms_only eval_rootProduct
assert_axioms_only eval_rootProduct_eq_zero_of_certificate
assert_axioms_only mem_roots_of_certificate

end
end Elkies28.RouteE
