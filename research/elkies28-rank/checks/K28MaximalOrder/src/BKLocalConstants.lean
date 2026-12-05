/-
Copyright: draft contributed to the Elkies-28 rank project.
-/
import Mathlib

/-!
# Brumer–Kramer local constants for the Elkies rank-28 curve, in Lean

The Brumer–Kramer bound, as restated in Klagsbrun–Sherman–Weigandt, *The Elkies curve has
rank 28 subject only to GRH* (arXiv:1606.07178), Proposition 3.1:

> Let `E/ℚ` have `E(ℚ)[2] = 0`, let `Δ` be the discriminant of `E`, let `Φm` be the set of
> primes of multiplicative reduction with `ord_p Δ` even, let `Φa` be the set of primes of
> additive reduction, and for `p ∈ Φa` let `n_p` be the number of primes of the cubic
> subfield `K` of `ℚ(E[2])` above `p`. Then
> `g(E) = dim_{𝔽₂} Cl(K)[2]`, `u(E) = 1` if `Δ < 0` and `2` if `Δ > 0`,
> `n(E) = #Φm + Σ_{p ∈ Φa} (n_p - 1)`, and `dim_{𝔽₂} Sel₂(E/ℚ) ≤ g(E) + u(E) + n(E)`.

This file does **not** prove the Brumer–Kramer inequality (that is the analytic/geometric
input, isolated below as `BrumerKramerInput`).  It compiles the *local arithmetic data* that
the inequality is instantiated with, for the Elkies curve `E28`:

* the discriminant identity `Δ = 2¹⁵·3⁶·5⁶·7⁴·11²·13⁴·17⁵·19³·48463·20650099·P₁·P₂`
  with `P₁`, `P₂` the two large prime factors (kernel-checked, `norm_num`);
* the exact valuation `ord_p Δ` at each of the twelve bad primes (kernel-checked, `decide`);
* the exact valuation `ord_p c₄` at each of them, which is what distinguishes multiplicative
  from additive reduction for a minimal model;
* the resulting BK constants `u = 2`, `#Φm = 4`, `Φa = {3}`, `n = 4 + (3 - 1) = 6`,
  `u + n = 8`, hence `dim Sel₂(E28/ℚ) ≤ g + 8 ≤ 28` at `g ≤ 20`.

## What is *not* kernel-checked here

1. `Nat.Prime P₁` and `Nat.Prime P₂`.  These are 41- and 78-digit numbers; `norm_num`'s
   primality proof is documented to overflow the kernel above 25 bits, so we take them as
   the named hypotheses `hP₁`, `hP₂`.  Both were verified with PARI/GP `isprime` (a proven
   APRCL test, not a pseudoprime test); see `scratch/local.gp` and `report.md`.
2. The splitting type `n_3 = 3` at the additive prime `3` ("3 splits completely in `K28`").
   This is a statement about the cubic field `K28 ⊂ ℚ(E28[2])`, not about `E28/ℚ`, and is
   taken from the KSW computation; it is carried as data, not proved.
3. The Brumer–Kramer inequality itself (`BrumerKramerInput`), and the standard descent input
   `rank ≤ dim Sel₂` (`DescentRankInput`).
-/

namespace ElkiesBK

open WeierstrassCurve

/-! ## 1. The curve, its discriminant and `c₄` -/

/-- `a₄` of the audited affine model of `E28`. -/
def a4 : ℤ := -20067762415575526585033208209338542750930230312178956502

/-- `a₆` of the audited affine model of `E28`. -/
def a6 : ℤ :=
  34481611795030556467032985690390720374855944359319180361266008296291939448732243429

/-- The audited affine model `y² + xy + y = x³ - x² + a₄x + a₆` of the Elkies curve. -/
def elk28 : Affine ℚ where
  a₁ := 1
  a₂ := -1
  a₃ := 1
  a₄ := (a4 : ℚ)
  a₆ := (a6 : ℚ)

/-- The discriminant of `E28`, in factored form (Klagsbrun–Sherman–Weigandt §3.1 data,
independently replayed with PARI/GP and Sage in `scratch/local.gp`). -/
theorem Δ_lit :
    elk28.Δ =
      ((2 ^ 15 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 * 48463 * 20650099 *
            315574902691581877528345013999136728634663121 *
            376018840263193489397987439236873583997122096511452343225772113000611087671413 : ℕ) :
        ℚ) := by
  simp only [elk28, a4, a6, Δ, b₂, b₄, b₆, b₈]
  norm_num

/-- `c₄` of the audited model. -/
def C4Z : ℕ := 963252595947625276081593994048250052044651054984589912081

theorem c4_eq : elk28.c₄ = (C4Z : ℚ) := by
  simp only [elk28, a4, a6, C4Z, c₄, b₂, b₄]
  norm_num

/-- The discriminant is positive. -/
theorem Δ_pos : 0 < elk28.Δ := by
  rw [Δ_lit]
  norm_num

/-- **The `toCharNeTwoNF` change of variables preserves the discriminant.**  In Mathlib
`W.toCharNeTwoNF = ⟨1, 0, ⅟2 * -W.a₁, ⅟2 * -W.a₃⟩` has scaling `u = 1`, and
`variableChange_Δ` reads `(C • W).Δ = ↑C.u⁻¹ ^ 12 * W.Δ`.  In particular the local
reduction data `ord_p Δ` — and hence `Φm`, `u` and `n` — is *identically* the same for the
normalized model used in `NormalDescent.lean`, even though that model has `a₁ = a₃ = 0` and
is no longer integral at `2`. -/
theorem Δ_toCharNeTwoNF : (elk28.toCharNeTwoNF • elk28).Δ = elk28.Δ := by
  rw [WeierstrassCurve.variableChange_Δ]
  simp [WeierstrassCurve.toCharNeTwoNF]

/-! ## 2. Exact valuations at the bad primes

`ExactVal p v n` is the kernel-checkable form of `ord_p n = v`.  The twelve bad primes and
their exponents are the ones computed by the Sage audit
`research/elkies28-rank/checks`-adjacent `.ultramath/smx3a2pac/m8/checks/local_bk_audit.sage`
(which also reports `is_global_minimal = True`), replayed here with GP. -/

/-- `p` occurs in `n` with exact exponent `v`.  An `abbrev` so that `decide` can find the
`Decidable` instance. -/
abbrev ExactVal (p v n : ℕ) : Prop := p ^ v ∣ n ∧ ¬p ^ (v + 1) ∣ n

/-- The small prime-power part of `Δ(E28)`. -/
def C : ℕ :=
  2 ^ 15 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 * 48463 * 20650099

/-- First large prime factor of `Δ(E28)`. -/
def P1 : ℕ := 315574902691581877528345013999136728634663121

/-- Second large prime factor of `Δ(E28)`. -/
def P2 : ℕ := 376018840263193489397987439236873583997122096511452343225772113000611087671413

/-- `|Δ(E28)|`, as a natural number. -/
def ΔZ : ℕ := C * P1 * P2

theorem ΔZ_eq_lit :
    ΔZ =
      2 ^ 15 * 3 ^ 6 * 5 ^ 6 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4 * 17 ^ 5 * 19 ^ 3 * 48463 * 20650099 *
        315574902691581877528345013999136728634663121 *
        376018840263193489397987439236873583997122096511452343225772113000611087671413 := by
  unfold ΔZ C P1 P2
  decide

theorem Δ_eq_nat : elk28.Δ = (ΔZ : ℚ) := by
  rw [Δ_lit, ΔZ_eq_lit]

/-! ### The exact valuation of `Δ` at each bad prime -/

theorem vD_2 : ExactVal 2 15 ΔZ := ⟨by decide, by decide⟩

theorem vD_3 : ExactVal 3 6 ΔZ := ⟨by decide, by decide⟩

theorem vD_5 : ExactVal 5 6 ΔZ := ⟨by decide, by decide⟩

theorem vD_7 : ExactVal 7 4 ΔZ := ⟨by decide, by decide⟩

theorem vD_11 : ExactVal 11 2 ΔZ := ⟨by decide, by decide⟩

theorem vD_13 : ExactVal 13 4 ΔZ := ⟨by decide, by decide⟩

theorem vD_17 : ExactVal 17 5 ΔZ := ⟨by decide, by decide⟩

theorem vD_19 : ExactVal 19 3 ΔZ := ⟨by decide, by decide⟩

theorem vD_48463 : ExactVal 48463 1 ΔZ := ⟨by decide, by decide⟩

theorem vD_20650099 : ExactVal 20650099 1 ΔZ := ⟨by decide, by decide⟩

theorem vD_P1 : ExactVal P1 1 ΔZ := ⟨by decide, by decide⟩

theorem vD_P2 : ExactVal P2 1 ΔZ := ⟨by decide, by decide⟩

/-! ### The exact valuation of `c₄` at each bad prime

`c₄` is a unit at every bad prime except `3`, where `ord_3 c₄ = 3`.  Together with
`ord_3 Δ = 6` this gives `3 · ord_3 c₄ = 9 ≥ 6 = ord_3 Δ`, i.e. additive reduction at `3`
(Silverman, *Advanced Topics*, IV.5: for a minimal model, reduction at `p` is multiplicative
iff `ord_p j < 0`, i.e. iff `3 ord_p c₄ < ord_p Δ`, and additive otherwise). -/

theorem vC_3 : ExactVal 3 3 C4Z := ⟨by decide, by decide⟩

theorem vC_2 : ¬2 ∣ C4Z := by decide

theorem vC_5 : ¬5 ∣ C4Z := by decide

theorem vC_7 : ¬7 ∣ C4Z := by decide

theorem vC_11 : ¬11 ∣ C4Z := by decide

theorem vC_13 : ¬13 ∣ C4Z := by decide

theorem vC_17 : ¬17 ∣ C4Z := by decide

theorem vC_19 : ¬19 ∣ C4Z := by decide

theorem vC_48463 : ¬48463 ∣ C4Z := by decide

theorem vC_20650099 : ¬20650099 ∣ C4Z := by decide

theorem vC_P1 : ¬P1 ∣ C4Z := by decide

theorem vC_P2 : ¬P2 ∣ C4Z := by decide

end ElkiesBK

namespace ElkiesBK

/-! ## 3. The BK local data as an explicit finite list

`LocalDatum p vDisc vC4 nAbove` records, at a bad prime `p`:

* `vDisc = ord_p Δ`,
* `vC4 = ord_p c₄`,
* `nAbove` = number of primes of the cubic subfield `K28 ⊂ ℚ(E28[2])` above `p`
  (only consulted for additive primes).

The reduction type is *computed* from `vDisc` and `vC4` by the standard criterion for a
minimal model (Silverman, *Advanced Topics*, IV.5 / Tate's algorithm): reduction at `p` is
multiplicative iff `ord_p j < 0`, and `j = c₄³/Δ`, so multiplicative iff
`3 · ord_p c₄ < ord_p Δ`, additive otherwise.  The audited model is globally minimal
(`is_global_minimal = True` in the Sage audit). -/

/-- The reduction type at a bad prime. -/
inductive RedType where
  /-- Multiplicative reduction (Kodaira `I_n`). -/
  | multiplicative
  /-- Additive reduction (`I_n*`, `II`, `III`, `IV`, …). -/
  | additive
  deriving DecidableEq, Repr

/-- Local BK datum at one bad prime. -/
structure LocalDatum where
  /-- the prime -/
  p : ℕ
  /-- exact exponent of `p` in `Δ` -/
  vDisc : ℕ
  /-- exact exponent of `p` in `c₄` -/
  vC4 : ℕ
  /-- number of primes of `K28` above `p` (consulted only when additive) -/
  nAbove : ℕ
  deriving DecidableEq, Repr

namespace LocalDatum

/-- `ord_p Δ` is even. -/
def evenValuation (d : LocalDatum) : Bool := d.vDisc % 2 == 0

/-- Multiplicative iff `3 ord_p c₄ < ord_p Δ` (minimal model). -/
def red (d : LocalDatum) : RedType :=
  if 3 * d.vC4 < d.vDisc then RedType.multiplicative else RedType.additive

end LocalDatum

/-- The ten bad primes of small size, paired with their `Δ`-exponents. -/
def smallPairs : List (ℕ × ℕ) :=
  [(2, 15), (3, 6), (5, 6), (7, 4), (11, 2), (13, 4), (17, 5), (19, 3), (48463, 1),
   (20650099, 1)]

/-- The ten bad primes of small size. -/
def smallPrimes : List ℕ := smallPairs.map (·.1)

theorem C_eq_prod : C = (smallPairs.map (fun x => x.1 ^ x.2)).prod := by
  unfold C smallPairs
  decide

/-- The ten small bad primes are prime (kernel-checked). -/
theorem prime_smallPairs : ∀ x ∈ smallPairs, x.1.Prime := by
  intro x hx
  simp only [smallPairs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **The BK local data of `E28`.**  The twelve primes listed are exactly the primes of bad
reduction (completeness: `prime_dvd_ΔZ`), the `vDisc` entries are the exact valuations
(`vDisc_spec`), the `vC4` entries are the exact `c₄`-valuations (`vC4_spec`), and `nAbove = 3`
at `p = 3` is KSW's computed splitting `3 = 𝔭₁𝔭₂𝔭₃` in `K28`. -/
def badData : List LocalDatum :=
  [⟨2, 15, 0, 0⟩, ⟨3, 6, 3, 3⟩, ⟨5, 6, 0, 0⟩, ⟨7, 4, 0, 0⟩, ⟨11, 2, 0, 0⟩,
   ⟨13, 4, 0, 0⟩, ⟨17, 5, 0, 0⟩, ⟨19, 3, 0, 0⟩, ⟨48463, 1, 0, 0⟩,
   ⟨20650099, 1, 0, 0⟩, ⟨P1, 1, 0, 0⟩, ⟨P2, 1, 0, 0⟩]

/-! ## 4. The BK counting functions -/

/-- `Φm`: multiplicative primes with even `Δ`-valuation. -/
def PhiM (L : List LocalDatum) : List ℕ :=
  (L.filter (fun d => decide (d.red = RedType.multiplicative) && d.evenValuation)).map (·.p)

/-- `Φa`: additive primes. -/
def PhiA (L : List LocalDatum) : List ℕ :=
  (L.filter (fun d => decide (d.red = RedType.additive))).map (·.p)

/-- `Σ_{p ∈ Φa} (n_p - 1)`. -/
def additiveSum (L : List LocalDatum) : ℕ :=
  ((L.filter (fun d => decide (d.red = RedType.additive))).map (fun d => d.nAbove - 1)).sum

/-- `n(E) = #Φm + Σ_{p ∈ Φa} (n_p - 1)`. -/
def nConst (L : List LocalDatum) : ℕ := (PhiM L).length + additiveSum L

/-- `|Δ(E28)|`, as an integer. -/
def Δint : ℤ := (ΔZ : ℤ)

/-- `u(E) = 1` if `Δ < 0`, `2` if `Δ > 0`. -/
def uConst (D : ℤ) : ℕ := if 0 < D then 2 else 1

/-- The Brumer–Kramer bound `g + u + n`. -/
def bkBound (g : ℕ) (L : List LocalDatum) : ℕ := g + uConst Δint + nConst L

/-! ## 5. The compiled counts -/

theorem badData_length : badData.length = 12 := by decide

theorem PhiM_eq : PhiM badData = [5, 7, 11, 13] := by decide

theorem PhiA_eq : PhiA badData = [3] := by decide

theorem PhiM_length : (PhiM badData).length = 4 := by decide

theorem additiveSum_eq : additiveSum badData = 2 := by decide

/-- The additive prime `3` has all three primes of `K28` above it (`n₃ = 3`). -/
theorem nAbove_additive :
    ((badData.filter (fun d => decide (d.red = RedType.additive))).map (·.nAbove)) = [3] := by
  decide

/-- `n(E28) = 4 + (3 - 1) = 6`. -/
theorem nConst_eq : nConst badData = 6 := by
  rw [nConst, PhiM_length, additiveSum_eq]

/-- `u(E28) = 2`, since `Δ(E28) > 0`. -/
theorem uConst_eq : uConst Δint = 2 := by
  unfold uConst Δint
  rw [ΔZ_eq_lit]
  norm_num

/-- `u + n = 8`. -/
theorem u_add_n : uConst Δint + nConst badData = 8 := by
  rw [uConst_eq, nConst_eq]

/-! ## 6. Faithfulness of the data to `Δ(E28)` -/

/-- The `vDisc` entries of `badData` are the true `Δ`-valuations. -/
theorem vDisc_all : badData.all (fun d => decide (ExactVal d.p d.vDisc ΔZ)) = true := by decide

theorem vDisc_spec {d : LocalDatum} (hd : d ∈ badData) : ExactVal d.p d.vDisc ΔZ :=
  of_decide_eq_true (List.all_eq_true.mp vDisc_all d hd)

/-- The `vC4` entries of `badData` are the true `c₄`-valuations. -/
theorem vC4_all : badData.all (fun d => decide (ExactVal d.p d.vC4 C4Z)) = true := by decide

theorem vC4_spec {d : LocalDatum} (hd : d ∈ badData) : ExactVal d.p d.vC4 C4Z :=
  of_decide_eq_true (List.all_eq_true.mp vC4_all d hd)

/-! ## 7. Completeness of the bad-prime list

This is the only place where the primality of the two large factors `P₁`, `P₂` is used.
Without it, a prime of even multiplicity inside `P₁` or `P₂` would be an extra element of
`Φm`, and the count `n = 6` could only be an inequality. -/

/-- A prime dividing a product of prime powers divides one of the bases. -/
theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (h : q ∣ (L.map (fun x => x.1 ^ x.2)).prod) :
    q ∈ L.map (·.1) := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil] at h; exact absurd h hq.not_dvd_one
  | cons x L ih =>
      obtain ⟨p, e⟩ := x
      simp only [List.map_cons, List.prod_cons] at h
      rcases hq.dvd_mul.mp h with h1 | h2
      · have hqp : q ∣ p := hq.dvd_of_dvd_pow h1
        have hp : p.Prime := hL (p, e) (by simp)
        have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        simp [hqeq]
      · exact List.mem_cons_of_mem _ (ih (fun y hy => hL y (by simp [hy])) h2)

/-- **Completeness of the bad-prime list**: every prime dividing `Δ(E28)` is one of the
twelve listed ones.  Uses `Nat.Prime P₁` and `Nat.Prime P₂` (PARI/GP `isprime`, a proven
APRCL test; not kernel-checked here). -/
theorem prime_dvd_ΔZ {q : ℕ} (hq : q.Prime) (hP1 : P1.Prime) (hP2 : P2.Prime)
    (h : q ∣ ΔZ) : q ∈ smallPrimes ∨ q = P1 ∨ q = P2 := by
  have hsplit : ΔZ = (smallPairs.map (fun x => x.1 ^ x.2)).prod * (P1 * P2) := by
    unfold ΔZ
    rw [C_eq_prod]
    ring
  rw [hsplit] at h
  rcases hq.dvd_mul.mp h with hC | h12
  · exact Or.inl (prime_dvd_prod_pow hq smallPairs prime_smallPairs hC)
  · rcases hq.dvd_mul.mp h12 with h1 | h2
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq hP1).mp h1))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hP2).mp h2))

/-! ## 8. Cross-checks against the Sage audit -/

/-- The reduction types derived here from `(ord_p Δ, ord_p c₄)` agree with the independent
Sage audit `local_bk_audit.sage`: multiplicative at all twelve bad primes except `3`. -/
theorem red_classification :
    badData.map (fun d => (d.p, d.red)) =
      [(2, RedType.multiplicative), (3, RedType.additive), (5, RedType.multiplicative),
       (7, RedType.multiplicative), (11, RedType.multiplicative),
       (13, RedType.multiplicative), (17, RedType.multiplicative),
       (19, RedType.multiplicative), (48463, RedType.multiplicative),
       (20650099, RedType.multiplicative), (P1, RedType.multiplicative),
       (P2, RedType.multiplicative)] := by
  decide

/-- `ord_p Δ` is even exactly at `3, 5, 7, 11, 13`; intersecting with the multiplicative
primes gives `Φm = {5, 7, 11, 13}`. -/
theorem even_valuation_list :
    (badData.filter (fun d => d.evenValuation)).map (·.p) = [3, 5, 7, 11, 13] := by
  decide

/-! ## 9. The Brumer–Kramer statement, isolated

The two structures below are the *only* mathematical inputs of the Brumer–Kramer route that
this file does not prove.  Everything else — the bad-prime list, `u`, `Φm`, `Φa`, `n`, and
the arithmetic `g + u + n = 20 + 8 = 28` — is derived from the kernel-checked data above. -/

/-- Brumer–Kramer, *The rank of elliptic curves over number fields* (Prop. 7.1), as
restated in Klagsbrun–Sherman–Weigandt, arXiv:1606.07178, Proposition 3.1: for `E/ℚ` with
`E(ℚ)[2] = 0`, `dim_{𝔽₂} Sel₂(E/ℚ) ≤ g(E) + u(E) + n(E)`. -/
structure BrumerKramerInput (dimSel g u n : ℕ) : Prop where
  /-- the inequality itself -/
  bound : dimSel ≤ g + u + n

/-- The standard consequence of the descent exact sequence
`0 → E(ℚ)/2E(ℚ) → Sel₂(E/ℚ) → X(E/ℚ)[2] → 0` together with triviality of the rational
2-torsion: the Mordell–Weil rank is at most `dim_{𝔽₂} Sel₂(E/ℚ)`. -/
structure DescentRankInput (rank dimSel : ℕ) : Prop where
  /-- the inequality itself -/
  bound : rank ≤ dimSel

/-- **The BK inequality at the compiled local data**: `dim Sel₂(E28/ℚ) ≤ g + 8`. -/
theorem bk_bound_tight {dimSel g : ℕ}
    (hBK : BrumerKramerInput dimSel g (uConst Δint) (nConst badData)) : dimSel ≤ g + 8 := by
  have h := hBK.bound
  rw [uConst_eq, nConst_eq] at h
  omega

/-- The BK bound evaluated at `g = 20` is exactly `28`. -/
theorem bkBound_eq_28 : bkBound 20 badData = 28 := by
  rw [bkBound, uConst_eq, nConst_eq]

/-- **`dim_{𝔽₂} Sel₂(E28/ℚ) ≤ 28`**, given the BK inequality and the class-group 2-rank
bound `g ≤ 20` (the latter is the content of the relation-matrix computation). -/
theorem dimSel_le_28 {dimSel g : ℕ}
    (hBK : BrumerKramerInput dimSel g (uConst Δint) (nConst badData)) (hg : g ≤ 20) :
    dimSel ≤ 28 := by
  have h := bk_bound_tight hBK
  omega

/-- **KSW Theorem 2(i).**  From Elkies' lower bound `28 ≤ rank E28(ℚ)`, the descent
inequality and the BK bound, the 2-rank of `Cl(K28)` is at least `20`.  This is the
direction in which the local constants produced here *drive* the class-group computation:
it says any relation-matrix nullity below `20` is impossible. -/
theorem classRank_ge_20 {rank dimSel g : ℕ} (hr : 28 ≤ rank)
    (hd : DescentRankInput rank dimSel)
    (hBK : BrumerKramerInput dimSel g (uConst Δint) (nConst badData)) : 20 ≤ g := by
  have h1 := hd.bound
  have h2 := bk_bound_tight hBK
  omega

/-- **Transfer to a concrete `𝔽₂`-vector space model of `Sel₂(E28/ℚ)`.**  In
`NormalDescent.lean` the model is
`W := Additive (e28Normal.selmerGroupA (𝓞 ℚ) (e28Normal.badPrimes (𝓞 ℚ)))` with the
`ZMod 2`-module structure `selmerZMod2Module`; by `Δ_toCharNeTwoNF` the local data compiled
here is literally the same for `e28Normal` as for the original minimal model `elk28`. -/
theorem selmer_finrank_le_28 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (d g : ℕ)
    (hd : Module.finrank (ZMod 2) V = d)
    (hBK : BrumerKramerInput d g (uConst Δint) (nConst badData)) (hg : g ≤ 20) :
    Module.finrank (ZMod 2) V ≤ 28 := by
  rw [hd]
  exact dimSel_le_28 hBK hg

/-- End-to-end shape: `rank E28(ℚ) ≤ 28` from the two isolated inputs. -/
theorem rank_le_28 {rank dimSel g : ℕ} (hd : DescentRankInput rank dimSel)
    (hBK : BrumerKramerInput dimSel g (uConst Δint) (nConst badData)) (hg : g ≤ 20) :
    rank ≤ 28 :=
  le_trans hd.bound (dimSel_le_28 hBK hg)

/-! ## 10. Axiom audit -/

#print axioms Δ_lit
#print axioms c4_eq
#print axioms Δ_pos
#print axioms Δ_toCharNeTwoNF
#print axioms vD_2
#print axioms vD_P1
#print axioms vD_P2
#print axioms vC_3
#print axioms vC_P2
#print axioms PhiM_eq
#print axioms PhiA_eq
#print axioms nConst_eq
#print axioms uConst_eq
#print axioms u_add_n
#print axioms vDisc_all
#print axioms vC4_all
#print axioms prime_smallPairs
#print axioms prime_dvd_prod_pow
#print axioms prime_dvd_ΔZ
#print axioms red_classification
#print axioms even_valuation_list
#print axioms bk_bound_tight
#print axioms bkBound_eq_28
#print axioms dimSel_le_28
#print axioms classRank_ge_20
#print axioms selmer_finrank_le_28
#print axioms rank_le_28

end ElkiesBK
