/-
Selmer–unit–class exact sequence: cardinal and `𝔽₂`-dimension bounds.

This file isolates the *algebraic* content of the Brumer–Kramer / KSW
(arXiv:1606.07178, Prop. 3.1) upper bound for the 2-Selmer group, on top of the
already compiled exact sequence of `LowerBoundLocal.lean`
(`sUnitToSelmer`, `toSClassGroup`, `ker_toSClassGroup`, `range_toSClassGroup`).

Main results:
* `SelmerUnitClass.natCard_selmer_le_units_mul_classTorsion` :
  `|Sel(K,S,n)| ≤ |S-units ⧸ (·)^n| · |Cl(S-integers)[n]|`  (exact sequence, unconditional);
* `SelmerUnitClass.finrank_selmer_le` : the `𝔽₂`-dimension form for `n = 2`;
* `SelmerUnitClass.finrank_selmer_le_numberField` : for a number field `F`,
  `dim_𝔽₂ Sel₂(F,S) ≤ u + |S| + 1 + g` with `u = NumberField.Units.rank F` and
  `g = dim_𝔽₂ Cl(S-integers)[2]`.

No analytic or geometric input is used; the sharper KSW count `u + n` (which
replaces `u + |S| + 1` by a locally computed constant) is *not* proved here.
-/
import DescentToSelmer

open WeierstrassCurve IsDedekindDomain Module

namespace SelmerUnitClass

/-! ## 1. The additive/multiplicative bridge for `n`-th power quotients -/

section Bridge

variable {G : Type*} [CommGroup G] (n : ℕ)

lemma ofMul_mem_range_lsmul_iff (x : G) :
    Additive.ofMul x ∈ LinearMap.range (LinearMap.lsmul ℤ (Additive G) n) ↔
      x ∈ (powMonoidHom n : G →* G).range := by
  rw [LinearMap.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    have hy2 : n • y = Additive.ofMul x := by simpa [LinearMap.lsmul_apply] using hy
    refine ⟨Additive.toMul y, ?_⟩
    show (Additive.toMul y) ^ n = x
    rw [← toMul_nsmul, hy2, toMul_ofMul]
  · rintro ⟨y, rfl⟩
    refine ⟨Additive.ofMul y, ?_⟩
    simp [LinearMap.lsmul_apply]

/-- The `n`-th power quotient of a commutative group and the `ModN` quotient of the
corresponding `ℤ`-module are equivalent. -/
noncomputable def quotPowEquivModN :
    (G ⧸ (powMonoidHom n : G →* G).range) ≃ ModN (Additive G) n :=
  Quotient.congr (Additive.ofMul : G ≃ Additive G) fun a b => by
    rw [QuotientGroup.leftRel_apply, Submodule.quotientRel_def]
    have hsub : Additive.ofMul a - Additive.ofMul b = Additive.ofMul (b⁻¹ * a) := by
      rw [sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul]
      exact congrArg _ (mul_comm _ _)
    rw [hsub, ofMul_mem_range_lsmul_iff,
      show b⁻¹ * a = (a⁻¹ * b)⁻¹ from by rw [mul_inv_rev, inv_inv], Subgroup.inv_mem_iff]

lemma natCard_quotPow_eq_natCard_modN :
    Nat.card (G ⧸ (powMonoidHom n : G →* G).range) = Nat.card (ModN (Additive G) n) :=
  Nat.card_congr (quotPowEquivModN n)

end Bridge

end SelmerUnitClass

/-! ## 2. The exact sequence `1 → S-units/(·)^n → Sel → Cl(S)[n] → 1` and its cardinal bound -/

namespace SelmerUnitClass

section Main

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R)) (n : ℕ)

include S n in
/-- `|S-units ⧸ (·)^n| = n ^ rank(S-units) · |S-units[n]|`, from the `ModN` computation. -/
theorem natCard_sUnit_quot_pow [NeZero n] [IsMulFG Rˣ] (hS : S.Finite) :
    Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) =
      n ^ finrank ℤ (Additive (S.unit K)) *
        Nat.card (Submodule.torsionBy ℤ (Additive (S.unit K)) n) := by
  haveI hfg : IsMulFG (S.unit K) := fg_sUnit K S hS
  haveI : Module.Finite ℤ (Additive (S.unit K)) := inferInstance
  rw [natCard_quotPow_eq_natCard_modN, ModN.natCard_modN]

include S n in
/-- **The exact-sequence cardinal bound.**
`|Sel(K,S,n)| ≤ |S-units ⧸ (·)^n| · |Cl(S-integers)[n]|`.

This is the algebraic content of the Brumer–Kramer / KSW bound: the Selmer group sits in
an exact sequence with the `S`-unit `n`-th-power quotient and the `n`-torsion of the ideal
class group.  The sharper KSW constant `u + n` requires the *local* analysis of the
individual primes, which is not part of this statement. -/
theorem natCard_selmer_le_units_mul_classTorsion [NeZero n] [IsMulFG Rˣ] (hS : S.Finite) :
    Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := n)) ≤
      Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) *
        Nat.card ((powMonoidHom n : ClassGroup (S.integer K) →*
          ClassGroup (S.integer K)).ker) := by
  haveI hfg : IsMulFG (S.unit K) := fg_sUnit K S hS
  haveI : Module.Finite ℤ (Additive (S.unit K)) := inferInstance
  haveI hfinMod : Module.Finite (ZMod n) (ModN (Additive (S.unit K)) n) := modN_finite_fix _ n
  haveI hfinModN : Finite (ModN (Additive (S.unit K)) n) := Module.finite_of_finite (ZMod n)
  haveI hfinQ : Finite (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) :=
    Finite.of_equiv _ (quotPowEquivModN (G := S.unit K) n).symm
  set φ := toSClassGroup (K := K) S n with hφ
  have h1 : Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := n)) =
      Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := n) ⧸ φ.ker) *
        Nat.card φ.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  have h2 : Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := n) ⧸ φ.ker) =
      Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have h3 : Nat.card φ.range =
      Nat.card ((powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker) := by
    rw [hφ, range_toSClassGroup]
  have h4 : Nat.card φ.ker ≤
      Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) := by
    rw [hφ, ker_toSClassGroup, ← range_sUnitModPowToSelmer]
    exact Nat.card_le_card_of_surjective _
      (MonoidHom.rangeRestrict_surjective (sUnitModPowToSelmer (K := K) S n))
  calc Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := n))
      = Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := n) ⧸ φ.ker) *
          Nat.card φ.ker := h1
    _ = Nat.card φ.range * Nat.card φ.ker := by rw [h2]
    _ = Nat.card ((powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker) *
          Nat.card φ.ker := by rw [h3]
    _ ≤ Nat.card ((powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker) *
          Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) := by
        gcongr
    _ = Nat.card (S.unit K ⧸ (powMonoidHom n : S.unit K →* S.unit K).range) *
          Nat.card ((powMonoidHom n : ClassGroup (S.integer K) →* ClassGroup (S.integer K)).ker) :=
        Nat.mul_comm _ _

end Main

end SelmerUnitClass

/-! ## 3. The `𝔽₂`-dimension form at `n = 2` -/

namespace SelmerUnitClass

section F2

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))

/-- Every element of `Sel(K,S,2)` is killed by `2`, so `Additive (Sel(K,S,2))` is a
`𝔽₂`-vector space. -/
instance instSelmerZMod2Module :
    Module (ZMod 2) (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) :=
  AddCommGroup.zmodModule (n := 2)
    (G := Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) fun x => by
  rw [two_nsmul]
  refine Additive.ofMul.injective ?_
  have hsq : (Additive.toMul x) ^ 2 = 1 :=
    Subtype.ext (Units.modPow.pow_eq_one (m := (Additive.toMul x).1))
  simpa [pow_two, toMul_add] using congrArg Additive.ofMul hsq

/-- `𝔽₂`-dimension of the 2-torsion of the ideal class group of `A`. -/
noncomputable def classTorsionRank2 (A : Type*) [CommRing A] [IsDedekindDomain A] : ℕ :=
  letI : Module (ZMod 2) (AddSubgroup.torsionBy (Additive (ClassGroup A)) 2) :=
    AddSubgroup.torsionBy.zmodModule
  Module.finrank (ZMod 2) (AddSubgroup.torsionBy (Additive (ClassGroup A)) 2)

/-- The two descriptions of the class-group 2-torsion agree.  A cosmetic `2 : ℤ` versus
`2 : ℕ` coercion is normalised first. -/
theorem natCard_classPowKer (A : Type*) [CommRing A] [IsDedekindDomain A] :
    Nat.card ((powMonoidHom 2 : ClassGroup A →* ClassGroup A).ker) =
      Nat.card (AddSubgroup.torsionBy (Additive (ClassGroup A)) 2) := by
  have hset : ∀ c : ClassGroup A,
      (c ∈ (powMonoidHom 2 : ClassGroup A →* ClassGroup A).ker) ↔
        Additive.ofMul c ∈ AddSubgroup.torsionBy (Additive (ClassGroup A)) 2 := by
    intro c
    rw [MonoidHom.mem_ker, powMonoidHom_apply,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from by norm_num,
      AddSubgroup.torsionBy.nsmul_iff]
    constructor
    · intro h
      simpa [pow_two, two_nsmul] using congrArg Additive.ofMul h
    · intro h
      simpa [pow_two, two_nsmul] using congrArg Additive.toMul h
  exact Nat.card_congr (Equiv.subtypeEquiv (Additive.ofMul) hset)

/-- `|Cl(A)[2]| = 2 ^ dim_𝔽₂ Cl(A)[2]`. -/
theorem natCard_classPowKer_eq_pow (A : Type*) [CommRing A] [IsDedekindDomain A]
    [Finite (ClassGroup A)] :
    Nat.card ((powMonoidHom 2 : ClassGroup A →* ClassGroup A).ker) =
      2 ^ classTorsionRank2 A := by
  letI : Module (ZMod 2) (AddSubgroup.torsionBy (Additive (ClassGroup A)) 2) :=
    AddSubgroup.torsionBy.zmodModule
  rw [natCard_classPowKer]
  simpa [classTorsionRank2] using Module.natCard_eq_pow_finrank (K := ZMod 2)
    (V := AddSubgroup.torsionBy (Additive (ClassGroup A)) 2)

end F2

end SelmerUnitClass

/-! ## 4. The `𝔽₂`-dimension bound and its number-field specialisation -/

namespace SelmerUnitClass

section Dim

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (S : Set (HeightOneSpectrum R))

include S in
/-- **Dimension form of the exact-sequence bound at `n = 2`.**
`dim_𝔽₂ Sel_2(K,S) ≤ rank_ℤ(S-units) + t + dim_𝔽₂ Cl(S-integers)[2]`, where `t` bounds the
`2`-torsion of the `S`-unit group (`|S-units[2]| ≤ 2^t`). -/
theorem finrank_selmer_le [IsMulFG Rˣ] (hS : S.Finite) [Finite (ClassGroup R)]
    [Finite (ClassGroup (S.integer K))] (t : ℕ)
    (ht : Nat.card (Submodule.torsionBy ℤ (Additive (S.unit K)) 2) ≤ 2 ^ t) :
    Module.finrank (ZMod 2) (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) ≤
      Module.finrank ℤ (Additive (S.unit K)) + t + classTorsionRank2 (S.integer K) := by
  haveI hfg : IsMulFG (S.unit K) := fg_sUnit K S hS
  haveI : Module.Finite ℤ (Additive (S.unit K)) := inferInstance
  haveI hfinSel : Finite (selmerGroup (R := R) (K := K) (S := S) (n := 2)) :=
    finite_selmerGroup R K S 2 hS
  haveI : Finite (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) := inferInstance
  have hcard := natCard_selmer_le_units_mul_classTorsion (R := R) (K := K) S 2 hS
  have hunits := natCard_sUnit_quot_pow (R := R) (K := K) S 2 hS
  have hcl : Nat.card ((powMonoidHom 2 : ClassGroup (S.integer K) →*
      ClassGroup (S.integer K)).ker) = 2 ^ classTorsionRank2 (S.integer K) :=
    natCard_classPowKer_eq_pow _
  have hsel : Nat.card (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) =
      2 ^ Module.finrank (ZMod 2)
        (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) := by
    simpa using Module.natCard_eq_pow_finrank (K := ZMod 2)
      (V := Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2)))
  have hselNat : Nat.card (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) =
      Nat.card (selmerGroup (R := R) (K := K) (S := S) (n := 2)) :=
    Nat.card_congr (Additive.ofMul :
      selmerGroup (R := R) (K := K) (S := S) (n := 2) ≃
        Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2)))
  have key : 2 ^ Module.finrank (ZMod 2)
        (Additive (selmerGroup (R := R) (K := K) (S := S) (n := 2))) ≤
      2 ^ (Module.finrank ℤ (Additive (S.unit K)) + t + classTorsionRank2 (S.integer K)) := by
    rw [← hsel, hselNat]
    refine hcard.trans ?_
    rw [hunits, hcl]
    calc 2 ^ Module.finrank ℤ (Additive (S.unit K)) *
          Nat.card (Submodule.torsionBy ℤ (Additive (S.unit K)) 2) *
            2 ^ classTorsionRank2 (S.integer K)
        ≤ 2 ^ Module.finrank ℤ (Additive (S.unit K)) * 2 ^ t *
            2 ^ classTorsionRank2 (S.integer K) := by gcongr
      _ = 2 ^ (Module.finrank ℤ (Additive (S.unit K)) + t + classTorsionRank2 (S.integer K)) := by
          rw [← pow_add, ← pow_add]
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 key

end Dim

section NumberField

open NumberField

variable (F : Type*) [Field F] [NumberField F]
  (S : Set (HeightOneSpectrum (𝓞 F)))

/-- The set of roots of `X ^ 2 - 1` in a field has at most two elements, phrased for the
`2`-torsion of the `S`-unit group: it is contained in `{1, -1}`. -/
theorem natCard_sUnit_torsion_two_le :
    Nat.card (Submodule.torsionBy ℤ (Additive (S.unit F)) 2) ≤ 2 := by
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
      have := congrArg (fun g : S.unit F => (((g : Fˣ)) : F)) h2
      simpa [hu, pow_two] using this
    have hprod : (u x - 1) * (u x + 1) = 0 := by
      have : (u x) ^ 2 - 1 = 0 := by rw [hu2]; ring
      linear_combination this
    rcases mul_eq_zero.mp hprod with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hne : (-1 : F) ≠ 1 := by
    intro h
    have := congrArg (· + 1) h
    norm_num at this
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
  exact (Nat.card_le_card_of_injective f hinj).trans_eq (by simp)

/-- **The Brumer–Kramer/KSW-shaped bound, unconditionally derived from the exact sequence.**
For a number field `F` and a finite set `S` of finite places,
`dim_𝔽₂ Sel₂(F,S) ≤ NumberField.Units.rank F + #S + 1 + dim_𝔽₂ Cl(𝓞_F)[2]`.

The KSW constant `u + n` is *sharper* than `rank F + #S + 1`; passing from this bound to
`u + n = 8` requires the local analysis of the individual bad primes. -/
theorem finrank_selmer_le_numberField (hS : S.Finite) :
    Module.finrank (ZMod 2)
        (Additive (selmerGroup (R := 𝓞 F) (K := F) (S := S) (n := 2))) ≤
      NumberField.Units.rank F + S.ncard + 1 + classTorsionRank2 (S.integer F) := by
  haveI : Finite (ClassGroup (𝓞 F)) := inferInstance
  haveI : IsMulFG (𝓞 F)ˣ := inferInstance
  haveI : Finite (ClassGroup (S.integer F)) := inferInstance
  have h := finrank_selmer_le (R := 𝓞 F) (K := F) S hS 1 (by
    simpa using natCard_sUnit_torsion_two_le F S)
  have hrank : Module.finrank ℤ (Additive (S.unit F)) = NumberField.Units.rank F + S.ncard :=
    finrank_sUnit_of_numberField F S hS
  rw [hrank] at h
  simpa only [hrank] using h

end NumberField

end SelmerUnitClass
