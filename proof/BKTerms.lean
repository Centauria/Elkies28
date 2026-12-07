/-
Brumer--Kramer / Klagsbrun--Sherman--Weigandt terms `g(E)`, `u(E)`, `n(E)`.

The definitions follow the paper statement verbatim
(Klagsbrun--Sherman--Weigandt, "The Elkies Curve has Rank 28 Subject only to GRH",
arXiv:1606.07178, Prop. 3.1 = Brumer--Kramer, Duke Math. J. 44 (1977), Prop. 7.1):

* `Φ_m` = primes `p` of multiplicative reduction with `ord_p Δ` even,
* `Φ_a` = primes of additive reduction, `n_p` = number of primes of `K` above `p`,
* `g(E) = dim_{F2} Cl(K)[2]` (a separate input, not defined here),
* `u(E) = 1` if `Δ < 0`, `u(E) = 2` if `Δ > 0`,
* `n(E) = #Φ_m + ∑_{p ∈ Φ_a} (n_p - 1)`.

The point of this file is that the `8 = u + n` of the project interface is *computed*
from these definitions on the published E28 data, not asserted as a magic number.
No theorem of Brumer--Kramer is proved here; see `BKClosedSelmer.lean` and `REPORT.md`.
-/
import Mathlib

namespace BKTerms

/-- KSW's `u(E)`: `1` if `Δ < 0`, `2` if `Δ > 0`. -/
def kswU (Δ : ℚ) : ℕ := if Δ < 0 then 1 else 2

/-- KSW's `n(E) = #Φ_m + ∑_{p ∈ Φ_a} (n_p - 1)`. -/
def kswN (Φm Φa : Finset ℕ) (np : ℕ → ℕ) : ℕ :=
  Φm.card + ∑ p ∈ Φa, (np p - 1)

/-- The Brumer--Kramer bound `dim Sel₂ ≤ g + u + n`, with `g`, `u`, `n` as in KSW. -/
def BKBound (sel g : ℕ) (Δ : ℚ) (Φm Φa : Finset ℕ) (np : ℕ → ℕ) : Prop :=
  sel ≤ g + kswU Δ + kswN Φm Φa np

/-! ### The numerical data for `E28` (KSW §3) -/

/-- `E28`: multiplicative primes with `ord_p Δ` even. -/
def e28Φm : Finset ℕ := {5, 7, 11, 13}

/-- `E28`: additive primes. -/
def e28Φa : Finset ℕ := {3}

/-- `E28`: `n_p` = number of primes of `K28` above `p`. The prime `3` splits completely
in `K28`, so `n_3 = 3`; all other primes of `Φ_a` do not occur. -/
def e28np (p : ℕ) : ℕ := if p = 3 then 3 else 0

/-- `Δ(E28) > 0`, as used by KSW (`u(E28) = 2`). This is the discriminant sign only;
we do not recompute the curve discriminant here. -/
def e28Δ : ℚ := 1

theorem e28_u : kswU e28Δ = 2 := by
  norm_num [kswU, e28Δ]

theorem e28_cardΦm : e28Φm.card = 4 := by
  decide

theorem e28_additive_contribution : ∑ p ∈ e28Φa, (e28np p - 1) = 2 := by
  decide

theorem e28_n : kswN e28Φm e28Φa e28np = 6 := by
  simp only [kswN, e28_cardΦm, e28_additive_contribution]

theorem e28_u_add_n : kswU e28Δ + kswN e28Φm e28Φa e28np = 8 := by
  rw [e28_u, e28_n]

/-- The number `8` of the project interface, derived from the KSW definitions:
`g + u + n = g + 2 + 6 = g + 8`. -/
theorem e28_bk_iff (sel g : ℕ) :
    BKBound sel g e28Δ e28Φm e28Φa e28np ↔ sel ≤ g + 8 := by
  rw [BKBound, e28_u, e28_n]

/-- The general split of the conductor term into its two bad-prime contributions. -/
theorem kswN_split (Φm Φa : Finset ℕ) (np : ℕ → ℕ) :
    kswN Φm Φa np = Φm.card + ∑ p ∈ Φa, (np p - 1) := rfl

end BKTerms
