/-
The closed (`S`-integral) 2-Selmer group versus the Brumer--Kramer bound `g + u + n`.

Content:
* `mem_sUnit_of_sq` : an `S`-unit that is a square in `Kˣ` is a square of an `S`-unit
  (the only valuation input; no Galois cohomology).
* `ker_sUnitToSelmer_two` : the kernel of `S.unit K → Sel(K,S,2)` is exactly the square
  subgroup, hence the `S`-unit square classes *inject* into the closed Selmer group.
* `natCard_selmer_ge` / `finrank_selmer_ge_numberField` : the exact-sequence
  lower bound `u_F + #S + t + g_S ≤ dim Sel`, where `u_F = NumberField.Units.rank F`,
  `t = dim` of the 2-torsion of the `S`-units and `g_S = classTorsionRank2 (S.integer F)`.
* `closed_selmer_not_bk_bound` : the negative control.  For `#S = 12` the closed
  `S`-integral Selmer group provably has dimension `≥ 12 + g_S`; it can therefore *not*
  satisfy the Brumer--Kramer bound `dim ≤ g + 8` with `g ≤ g_S`.  So the closed object
  of `SelmerUnitClass.lean` is **not** the `Sel₂(E/ℚ)` of Brumer--Kramer/KSW, and the
  gap (`#S + t` versus `n = 6`) is exactly the bad-prime local analysis.
* `bk_bound_of_local_decomposition` : the positive shape.  The same exact sequence does
  give `dim Sel ≤ g + u + (nU + nC)` as soon as the two *separate* local inputs
  (`u`-side and class side) are supplied with constants `nU`, `nC`.

Nothing here proves Brumer--Kramer; see `REPORT.md` for the precise obstruction.
-/
import SelmerUnitClass
import BKTerms

open WeierstrassCurve IsDedekindDomain Module
open SelmerUnitClass

namespace BKClosed

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))

/-! ## 1. Squares of `S`-units -/

/-- In `WithZero (Multiplicative ℤ)` (the value monoid of a valuation) an element whose
square is `1` is `1`. -/
lemma pow_two_eq_one_of_value {a : WithZero (Multiplicative ℤ)} (h : a ^ 2 = 1) : a = 1 := by
  cases a with
  | zero => simp at h
  | coe m =>
    rw [pow_two] at h
    have h1 : (↑(m * m) : WithZero (Multiplicative ℤ)) = ↑(1 : Multiplicative ℤ) := by
      simpa using h
    have h2 : Multiplicative.toAdd m + Multiplicative.toAdd m = 0 := by
      simpa using congrArg Multiplicative.toAdd (WithZero.coe_inj.mp h1)
    have h3 : Multiplicative.toAdd m = 0 := by omega
    have hm : m = 1 := by
      simpa using congrArg Multiplicative.ofAdd h3
    rw [hm]
    simp

/-- If `u` is an `S`-unit and `u = w ^ 2` in `Kˣ`, then `w` is an `S`-unit: outside `S`
the valuation of `w` has square `1`, hence is `1`. -/
lemma mem_sUnit_of_sq {u w : Kˣ} (hu : u ∈ S.unit K) (hw : w ^ 2 = u) : w ∈ S.unit K := by
  intro v hv
  have h1 : v.valuation K (u : K) = 1 := hu v hv
  have h3 : v.valuation K ((w ^ 2 : Kˣ) : K) = 1 := by rw [hw]; exact h1
  rw [Units.val_pow_eq_pow_val, map_pow] at h3
  exact pow_two_eq_one_of_value h3

/-! ## 2. The kernel of `S.unit K → Sel(K,S,2)` is the square subgroup -/

lemma ker_sUnitToSelmer_two :
    (sUnitToSelmer K S 2).ker = (powMonoidHom 2 : S.unit K →* S.unit K).range := by
  ext u
  constructor
  · intro hu
    rw [MonoidHom.mem_ker] at hu
    have h : (QuotientGroup.mk (u : Kˣ) : Units.modPow K 2) = 1 := by
      have := congrArg Subtype.val hu
      simpa [coe_sUnitToSelmer] using this
    obtain ⟨w, hw⟩ := (Units.modPow.mk_eq_one_iff (α := K) 2).mp h
    exact ⟨⟨w, mem_sUnit_of_sq S u.property hw⟩, Subtype.ext hw⟩
  · rintro ⟨y, hy⟩
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    rw [coe_sUnitToSelmer]
    exact (Units.modPow.mk_eq_one_iff (α := K) 2).mpr
      ⟨(y : Kˣ), by simpa using congrArg Subtype.val hy⟩

/-- `S`-unit square classes inject into the closed Selmer group. -/
lemma injective_sUnitModPowToSelmer_two :
    Function.Injective (sUnitModPowToSelmer (K := K) (S := S) (n := 2)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [eq_bot_iff]
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  induction x using QuotientGroup.induction_on with
  | H u =>
    have hu : sUnitToSelmer K S 2 u = 1 := by
      simpa [sUnitModPowToSelmer] using hx
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
    rw [← ker_sUnitToSelmer_two (K := K) S]
    exact MonoidHom.mem_ker.mpr hu

/-- The `S`-unit square classes and the range of `S.unit K → Sel` have the same
cardinality (the map is injective modulo squares). -/
lemma natCard_range_sUnitToSelmer :
    Nat.card ↥(sUnitToSelmer K S 2).range =
      Nat.card (S.unit K ⧸ (powMonoidHom 2 : S.unit K →* S.unit K).range) := by
  have hrange_eq : (sUnitModPowToSelmer (K := K) (S := S) (n := 2)).range =
      (sUnitToSelmer K S 2).range := range_sUnitModPowToSelmer K S 2
  rw [← hrange_eq]
  exact (Nat.card_congr (Equiv.ofInjective _ (injective_sUnitModPowToSelmer_two S))).symm

/-! ## 3. The exact-sequence lower bound for the closed Selmer group -/

include S in
/-- `2 ^ (finrank ℤ (Additive (S.unit K)) + t) ≤ |ker (Sel → Cl(S-integers))|`: the whole
`S`-unit square-class group sits inside the Selmer group. -/
theorem natCard_ker_toSClassGroup_ge [IsMulFG Rˣ] (hS : S.Finite) (t : ℕ)
    (ht : 2 ^ t ≤ Nat.card (Submodule.torsionBy ℤ (Additive (S.unit K)) 2)) :
    2 ^ (Module.finrank ℤ (Additive (S.unit K)) + t) ≤
      Nat.card (toSClassGroup (K := K) S 2).ker := by
  haveI hfg : IsMulFG (S.unit K) := fg_sUnit K S hS
  haveI : Module.Finite ℤ (Additive (S.unit K)) := inferInstance
  rw [ker_toSClassGroup, natCard_range_sUnitToSelmer S,
    natCard_sUnit_quot_pow (R := R) (K := K) S 2 hS, pow_add]
  exact Nat.mul_le_mul_left _ ht

include S in
/-- **Exact-sequence lower bound.** `u + #S + t + g_S ≤ dim Sel` for the closed
`S`-integral Selmer group, `u = finrank ℤ (Additive (S.unit K))`. -/
theorem natCard_selmer_ge [IsMulFG Rˣ] [Finite (ClassGroup R)] (hS : S.Finite) (t : ℕ)
    (ht : 2 ^ t ≤ Nat.card (Submodule.torsionBy ℤ (Additive (S.unit K)) 2)) :
    2 ^ (Module.finrank ℤ (Additive (S.unit K)) + t + classTorsionRank2 (S.integer K)) ≤
      Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := 2)) := by
  haveI hfg : IsMulFG (S.unit K) := fg_sUnit K S hS
  haveI : Module.Finite ℤ (Additive (S.unit K)) := inferInstance
  haveI hfin : Finite (selmerGroup (R := R) (K := K) (S := S) (n := 2)) :=
    finite_selmerGroup R K S 2 hS
  set φ := toSClassGroup (K := K) S 2 with hφ
  have hsplit : Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := 2)) =
      Nat.card φ.range * Nat.card φ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (s := φ.ker)]
    congr 1
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hrange : Nat.card φ.range = 2 ^ classTorsionRank2 (S.integer K) := by
    rw [hφ, range_toSClassGroup]
    exact natCard_classPowKer_eq_pow (S.integer K)
  have hker : 2 ^ (Module.finrank ℤ (Additive (S.unit K)) + t) ≤ Nat.card φ.ker := by
    rw [hφ]
    exact natCard_ker_toSClassGroup_ge S hS t ht
  calc 2 ^ (Module.finrank ℤ (Additive (S.unit K)) + t + classTorsionRank2 (S.integer K))
      = 2 ^ (Module.finrank ℤ (Additive (S.unit K)) + t) *
          2 ^ classTorsionRank2 (S.integer K) := pow_add _ _ _
    _ ≤ Nat.card φ.ker * Nat.card φ.range := Nat.mul_le_mul hker hrange.ge
    _ = Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := 2)) := by
        rw [hsplit, Nat.mul_comm]

include S in
/-- Dimension form of the exact-sequence lower bound. -/
theorem finrank_selmer_ge [IsMulFG Rˣ] [Finite (ClassGroup R)]
    [Finite (ClassGroup (S.integer K))] (hS : S.Finite) (t : ℕ)
    (ht : 2 ^ t ≤ Nat.card (Submodule.torsionBy ℤ (Additive (S.unit K)) 2)) :
    Module.finrank ℤ (Additive (S.unit K)) + t + classTorsionRank2 (S.integer K) ≤
      Module.finrank (ZMod 2) (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) := by
  haveI hfin : Finite (selmerGroup (R := R) (K := K) (S := S) (n := 2)) :=
    finite_selmerGroup R K S 2 hS
  haveI : Finite (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) := inferInstance
  have h2 := natCard_selmer_ge S hS t ht
  have hsel : Nat.card (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) =
      2 ^ Module.finrank (ZMod 2)
        (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) := by
    simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2)))
  have hcard : Nat.card (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) =
      Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := 2)) :=
    Nat.card_congr (Additive.ofMul :
      selmerGroup (R := R) (K := K) (S := S) (n := 2) ≃
        Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2)))
  rw [← hcard, hsel] at h2
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h2

include S in
/-- **Equality form of the Kummer sequence** (the exact algebra the direction asks for):
`|Sel(K,S,2)| = |S-units ⧸ squares| · |Cl(S-integers)[2]|` — not merely `≤`.
There is no slack in the exact sequence: the `S`-unit square classes embed and the class
group `2`-torsion is exactly the image. -/
theorem natCard_selmer_eq [IsMulFG Rˣ] [Finite (ClassGroup R)] (hS : S.Finite) :
    Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := 2)) =
      Nat.card (S.unit K ⧸ (powMonoidHom 2 : S.unit K →* S.unit K).range) *
        2 ^ classTorsionRank2 (S.integer K) := by
  haveI hfg : IsMulFG (S.unit K) := fg_sUnit K S hS
  haveI : Module.Finite ℤ (Additive (S.unit K)) := inferInstance
  haveI hfin : Finite (selmerGroup (R := R) (K := K) (S := S) (n := 2)) :=
    finite_selmerGroup R K S 2 hS
  set φ := toSClassGroup (K := K) S 2 with hφ
  have hsplit : Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := 2)) =
      Nat.card φ.range * Nat.card φ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (s := φ.ker)]
    congr 1
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hrange : Nat.card φ.range = 2 ^ classTorsionRank2 (S.integer K) := by
    rw [hφ, range_toSClassGroup]
    exact natCard_classPowKer_eq_pow (S.integer K)
  have hker : Nat.card φ.ker =
      Nat.card (S.unit K ⧸ (powMonoidHom 2 : S.unit K →* S.unit K).range) := by
    rw [hφ, ker_toSClassGroup]
    exact natCard_range_sUnitToSelmer S
  rw [hsplit, hrange, hker, Nat.mul_comm]

/-! ## 4. Number-field specialization and the negative control -/

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F]

include F in
/-- `u_F + #S + t + g_S ≤ dim Sel` for a number field `F`, with `u_F = Units.rank F`. -/
theorem finrank_selmer_ge_numberField (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (t : ℕ) (ht : 2 ^ t ≤ Nat.card (Submodule.torsionBy ℤ (Additive (S.unit F)) 2)) :
    NumberField.Units.rank F + S.ncard + t + classTorsionRank2 (S.integer F) ≤
      Module.finrank (ZMod 2)
        (Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := 2))) := by
  haveI : Finite (ClassGroup (𝓞 F)) := inferInstance
  haveI : IsMulFG (𝓞 F)ˣ := inferInstance
  haveI : Finite (ClassGroup (S.integer F)) := inferInstance
  have h := finrank_selmer_ge (R := 𝓞 F) (K := F) S hS t ht
  rw [finrank_sUnit_of_numberField F S hS] at h
  exact h

include F in
/-- The `2`-torsion of the `S`-units of a number field is finite: it is contained in
`{1, -1}`.  (Same injection into `Fin 2` as `natCard_sUnit_torsion_two_le`.) -/
lemma finite_torsion_two_sUnit (S : Set (HeightOneSpectrum (𝓞 F))) :
    Finite ↥(Submodule.torsionBy ℤ (Additive (S.unit F)) 2) := by
  classical
  set u : Submodule.torsionBy ℤ (Additive (S.unit F)) 2 → F :=
    fun x => (((Additive.toMul (x : Additive (S.unit F)) : S.unit F) : Fˣ) : F) with hu
  have key : ∀ x, u x = 1 ∨ u x = -1 := by
    intro x
    have hx : (2 : ℕ) • (x : Additive (S.unit F)) = 0 :=
      AddSubgroup.torsionBy.nsmul_iff.mp x.2
    have h2 : Additive.toMul (x : Additive (S.unit F)) *
        Additive.toMul (x : Additive (S.unit F)) = 1 := by
      have hb := congrArg Additive.toMul hx
      simpa only [two_nsmul, toMul_add, toMul_zero] using hb
    have hu2 : (u x) ^ 2 = 1 := by
      have hh := congrArg (fun g : S.unit F => (((g : Fˣ)) : F)) h2
      simpa [hu, pow_two] using hh
    have hprod : (u x - 1) * (u x + 1) = 0 := by
      have h3 : (u x) ^ 2 - 1 = 0 := by rw [hu2]; ring
      linear_combination h3
    rcases mul_eq_zero.mp hprod with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hne : (-1 : F) ≠ 1 := by
    intro h
    have h2 := congrArg (· + 1) h
    norm_num at h2
  set f : Submodule.torsionBy ℤ (Additive (S.unit F)) 2 → Fin 2 :=
    fun x => if u x = 1 then 0 else 1 with hf
  have hinj : Function.Injective f := by
    intro x y hxy
    have hx := key x
    have hy := key y
    have hval : u x = u y := by
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy]
      · exfalso
        have h1 : f x = 0 := by simp only [hf]; rw [if_pos hx]
        have h2 : f y = 1 := by simp only [hf]; rw [if_neg (by rw [hy]; exact hne)]
        rw [h1, h2] at hxy; exact absurd hxy (by decide)
      · exfalso
        have h1 : f x = 1 := by simp only [hf]; rw [if_neg (by rw [hx]; exact hne)]
        have h2 : f y = 0 := by simp only [hf]; rw [if_pos hy]
        rw [h1, h2] at hxy; exact absurd hxy (by decide)
      · rw [hx, hy]
    refine Subtype.ext (Additive.ofMul.injective (Subtype.ext (Units.ext ?_)))
    exact hval
  exact Finite.of_injective f hinj

include F in
/-- **Negative control.**  If `S` has `12` elements then the closed `S`-integral Selmer
group has dimension at least `12 + g_S`, so it cannot obey `dim ≤ g + 8` for any `g`
with `g ≤ g_S`.  (In the K28 situation `g_S ≥ g = dim Cl(K28)[2]`; the closed object is
strictly larger than the Brumer--Kramer `Sel₂(E/ℚ)`.) -/
theorem closed_selmer_not_bk_bound (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (g : ℕ) (h12 : S.ncard = 12) (hg : g ≤ classTorsionRank2 (S.integer F))
    (hbound : Module.finrank (ZMod 2)
        (Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := 2))) ≤ g + 8) : False := by
  haveI hT : Finite ↥(Submodule.torsionBy ℤ (Additive (S.unit F)) 2) :=
    finite_torsion_two_sUnit F S
  have hpos : (1 : ℕ) ≤ Nat.card (Submodule.torsionBy ℤ (Additive (S.unit F)) 2) := by
    haveI : Nonempty ↥(Submodule.torsionBy ℤ (Additive (S.unit F)) 2) :=
      ⟨0, Submodule.zero_mem _⟩
    exact Nat.card_pos
  have hge := finrank_selmer_ge_numberField F S hS 0 (by simpa using hpos)
  rw [h12] at hge
  omega

include F in
/-- The Brumer--Kramer-shaped split: the exact sequence gives the bound `g + u + (nU + nC)`
as soon as the `u`-side and the class side are bounded separately by `u + nU` and
`g + nC`.  (For the closed Selmer group the `u`-side is `u_F + #S + t`, so getting
`nU = 4` needs the bad-prime input; see `REPORT.md`.) -/
theorem bk_bound_of_local_decomposition (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (t u g nU nC : ℕ)
    (hU : Module.finrank ℤ (Additive (S.unit F)) + t ≤ u + nU)
    (hC : classTorsionRank2 (S.integer F) ≤ g + nC)
    (ht : Nat.card (Submodule.torsionBy ℤ (Additive (S.unit F)) 2) ≤ 2 ^ t) :
    Module.finrank (ZMod 2)
        (Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := 2))) ≤
      g + u + (nU + nC) := by
  haveI : Finite (ClassGroup (𝓞 F)) := inferInstance
  haveI : IsMulFG (𝓞 F)ˣ := inferInstance
  haveI : Finite (ClassGroup (S.integer F)) := inferInstance
  have h := finrank_selmer_le (R := 𝓞 F) (K := F) S hS t ht
  omega

include F in
/-- **The sharp constant of the exact sequence.**  Any bound of the shape
`dim Sel ≤ g_S + C` for the closed `S`-integral Selmer group forces `C ≥ u_F + #S + t`.
There is no slack to squeeze: the Kummer sequence already accounts for every dimension. -/
theorem closed_selmer_constant_ge (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (g t C : ℕ) (ht : 2 ^ t ≤ Nat.card (Submodule.torsionBy ℤ (Additive (S.unit F)) 2))
    (hg : g ≤ classTorsionRank2 (S.integer F))
    (hbound : Module.finrank (ZMod 2)
        (Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := 2))) ≤ g + C) :
    NumberField.Units.rank F + S.ncard + t ≤ C := by
  have hge := finrank_selmer_ge_numberField F S hS t ht
  omega

include F in
/-- **The closed Selmer group cannot satisfy Brumer--Kramer/KSW with the E28 terms.**
With the paper's own quantities `u(E28) = 2` and `n(E28) = 6` (see `BKTerms`), the bound
`dim Sel ≤ g + u + n` fails for every closed `S`-integral Selmer group with `#S = 12`. -/
theorem closed_selmer_fails_ksw_e28 (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (g : ℕ) (h12 : S.ncard = 12) (hg : g ≤ classTorsionRank2 (S.integer F))
    (hbound : Module.finrank (ZMod 2)
        (Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := 2))) ≤
      g + BKTerms.kswU BKTerms.e28Δ +
        BKTerms.kswN BKTerms.e28Φm BKTerms.e28Φa BKTerms.e28np) : False := by
  have hb : Module.finrank (ZMod 2)
      (Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := 2))) ≤ g + 8 := by
    refine hbound.trans ?_
    rw [Nat.add_assoc, BKTerms.e28_u_add_n]
  exact closed_selmer_not_bk_bound F S hS g h12 hg hb

end NumberField

end BKClosed

#print axioms BKClosed.mem_sUnit_of_sq
#print axioms BKClosed.ker_sUnitToSelmer_two
#print axioms BKClosed.injective_sUnitModPowToSelmer_two
#print axioms BKClosed.natCard_selmer_ge
#print axioms BKClosed.finrank_selmer_ge_numberField
#print axioms BKClosed.closed_selmer_not_bk_bound
#print axioms BKClosed.bk_bound_of_local_decomposition
#print axioms BKClosed.natCard_selmer_eq
#print axioms BKClosed.finite_torsion_two_sUnit
#print axioms BKClosed.closed_selmer_constant_ge
#print axioms BKClosed.closed_selmer_fails_ksw_e28
#print axioms BKTerms.e28_bk_iff
