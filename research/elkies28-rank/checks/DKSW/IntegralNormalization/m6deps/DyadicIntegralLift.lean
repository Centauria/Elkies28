import MinusGroupRingBasis

/-!
# Integral representatives of normalized dyadic minus-group-ring elements

If multiplication by `2^k` of an element of the dyadic minus group ring is the
base change of an integral element, then the original element itself has an
integral representative.  The proof uses the explicit orbit basis and the
intersection `ℤ ∩ 2^k ℤ₂ = 2^k ℤ`.  No integral representative is assumed.
-/

noncomputable section
open scoped Classical BigOperators MonoidAlgebra
open New.OddPart.RitterWeiss.Tate

namespace DKSW.IntegralLift

open New.BrumerStark

/-- The explicit orbit bases are compatible with coefficient change. -/
theorem minusGroupRingMap_basis
    {R₁ R₂ G : Type*} [CommRing R₁] [CommRing R₂] [CommGroup G]
    (f : R₁ →+* R₂) {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (q : G ⧸ Subgroup.zpowers c) :
    minusGroupRingMap f c (minusGroupRingBasis R₁ G hc2 hc1 q) =
      minusGroupRingBasis R₂ G hc2 hc1 q := by
  rw [minusGroupRingBasis_apply, minusGroupRingBasis_apply]
  change Ideal.Quotient.mk _
    (MonoidAlgebra.mapRingHom G f
      (MonoidAlgebra.single (Quotient.out q) (1 : R₁))) = _
  simp

/-- Coordinates in the explicit orbit basis map by the coefficient ring hom. -/
theorem minusGroupRingMap_repr
    {R₁ R₂ G : Type*} [CommRing R₁] [CommRing R₂] [CommGroup G] [Finite G]
    (f : R₁ →+* R₂) {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (y : minusGroupRing R₁ G c) (q : G ⧸ Subgroup.zpowers c) :
    (minusGroupRingBasis R₂ G hc2 hc1).repr (minusGroupRingMap f c y) q =
      f ((minusGroupRingBasis R₁ G hc2 hc1).repr y q) := by
  let b₁ := minusGroupRingBasis R₁ G hc2 hc1
  let b₂ := minusGroupRingBasis R₂ G hc2 hc1
  letI : Fintype (G ⧸ Subgroup.zpowers c) := Fintype.ofFinite _
  have hsum : y = ∑ q', b₁.repr y q' • b₁ q' := (b₁.sum_repr y).symm
  conv_lhs => rw [hsum]
  have hlin : minusGroupRingMap f c (∑ q', b₁.repr y q' • b₁ q') =
      ∑ q', f (b₁.repr y q') • b₂ q' := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [Algebra.smul_def, map_mul, minusGroupRingMap_basis, Algebra.smul_def]
    congr 1
    have hmap_single : MonoidAlgebra.mapRingHom G f
        (MonoidAlgebra.single (1 : G) (b₁.repr y q')) =
        MonoidAlgebra.single 1 (f (b₁.repr y q')) := by simp
    change Ideal.Quotient.mk _
      (MonoidAlgebra.mapRingHom G f
        (MonoidAlgebra.single 1 (b₁.repr y q'))) = _
    rw [hmap_single]
    rfl
  rw [hlin, map_sum]
  change (Finsupp.applyAddHom q) (∑ q', b₂.repr (f (b₁.repr y q') • b₂ q')) = _
  rw [map_sum, Finset.sum_eq_single q]
  · simp
    change f (b₁.repr y q) = f (b₁.repr y q)
    rfl
  · intro q' _ hq'
    simp [Finsupp.single_eq_of_ne hq'.symm]
  · intro hnot
    exact absurd (Finset.mem_univ q) hnot

/-- An element divided by a power of two in the dyadic minus ring already has
an integral representative, with the same exact normalization. -/
theorem exists_integral_quotient_of_mul_two_pow
    {G : Type*} [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (k : ℕ)
    (Θ : minusGroupRing ℤ G c) (δ : minusGroupRing ℤ_[2] G c)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] G c) ^ k =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c Θ) :
    ∃ ε : minusGroupRing ℤ G c,
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c ε = δ ∧
      ε * (2 : minusGroupRing ℤ G c) ^ k = Θ := by
  let bZ := minusGroupRingBasis ℤ G hc2 hc1
  let b₂ := minusGroupRingBasis ℤ_[2] G hc2 hc1
  letI : Fintype (G ⧸ Subgroup.zpowers c) := Fintype.ofFinite _
  have hmul₂ (x : minusGroupRing ℤ_[2] G c) :
      x * (2 : minusGroupRing ℤ_[2] G c) ^ k = ((2 : ℤ_[2]) ^ k) • x := by
    rw [Algebra.smul_def, map_pow, map_ofNat, mul_comm]
  have hcoeff (q : G ⧸ Subgroup.zpowers c) :
      ((2 : ℤ_[2]) ^ k) ∣ (bZ.repr Θ q : ℤ_[2]) := by
    have h := congrArg (fun x : minusGroupRing ℤ_[2] G c ↦ b₂.repr x q) hδ
    rw [hmul₂, map_smul, Finsupp.smul_apply] at h
    change ((2 : ℤ_[2]) ^ k) * b₂.repr δ q = _ at h
    rw [minusGroupRingMap_repr] at h
    exact ⟨b₂.repr δ q, h.symm⟩
  let d : (G ⧸ Subgroup.zpowers c) → ℤ := fun q ↦
    Classical.choose ((PadicInt.pow_p_dvd_int_iff k (bZ.repr Θ q)).mp (hcoeff q))
  have hd (q : G ⧸ Subgroup.zpowers c) :
      bZ.repr Θ q = (2 ^ k : ℤ) * d q :=
    Classical.choose_spec ((PadicInt.pow_p_dvd_int_iff k (bZ.repr Θ q)).mp (hcoeff q))
  let ε : minusGroupRing ℤ G c :=
    bZ.repr.symm (Finsupp.equivFunOnFinite.symm d)
  have hε (q : G ⧸ Subgroup.zpowers c) : bZ.repr ε q = d q := by
    simp [ε]
  have hcast (q : G ⧸ Subgroup.zpowers c) :
      ((2 : ℤ_[2]) ^ k) * b₂.repr δ q = ((2 : ℤ_[2]) ^ k) * (d q : ℤ_[2]) := by
    have h := congrArg (fun x : minusGroupRing ℤ_[2] G c ↦ b₂.repr x q) hδ
    rw [hmul₂, map_smul, Finsupp.smul_apply] at h
    change ((2 : ℤ_[2]) ^ k) * b₂.repr δ q = _ at h
    rw [minusGroupRingMap_repr, hd] at h
    simpa [Nat.cast_pow] using h
  have hδcoord (q : G ⧸ Subgroup.zpowers c) : b₂.repr δ q = (d q : ℤ_[2]) := by
    apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℤ_[2]) ≠ 0))
    exact hcast q
  have hmap : minusGroupRingMap (Int.castRingHom ℤ_[2]) c ε = δ := by
    apply b₂.ext_elem
    intro q
    rw [minusGroupRingMap_repr, hε, hδcoord]
    rfl
  have hnorm : ε * (2 : minusGroupRing ℤ G c) ^ k = Θ := by
    apply bZ.ext_elem
    intro q
    have hmulZ : ε * (2 : minusGroupRing ℤ G c) ^ k = ((2 : ℤ) ^ k) • ε := by
      rw [Algebra.smul_def, map_pow, map_ofNat, mul_comm]
    rw [hmulZ, map_smul, Finsupp.smul_apply]
    change ((2 : ℤ) ^ k) * bZ.repr ε q = bZ.repr Θ q
    rw [hε, hd]
  exact ⟨ε, hmap, hnorm⟩

/-- Quotient-lift version: the normalized dyadic element comes from an actual
integral group-ring element, not merely from an abstract isomorphic ring. -/
theorem exists_integral_groupRing_of_mul_two_pow
    {G : Type*} [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) (k : ℕ)
    (Θ : MonoidAlgebra ℤ G) (δ : minusGroupRing ℤ_[2] G c)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] G c) ^ k =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ)) :
    ∃ ε : MonoidAlgebra ℤ G,
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ ∧
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1})
          (ε * (2 : MonoidAlgebra ℤ G) ^ k) =
        Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ := by
  obtain ⟨ε, hmap, hnorm⟩ := exists_integral_quotient_of_mul_two_pow hc2 hc1 k
    (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ) δ hδ
  obtain ⟨ε₀, rfl⟩ := Ideal.Quotient.mk_surjective ε
  refine ⟨ε₀, hmap, ?_⟩
  rw [map_mul, map_pow]
  exact hnorm

#print axioms exists_integral_quotient_of_mul_two_pow
#print axioms exists_integral_groupRing_of_mul_two_pow

end DKSW.IntegralLift


namespace DKSW.IntegralLift

open New.BrumerStark

/-- Integer multiplication by two is injective on an integral group ring. -/
theorem eq_zero_of_two_mul_eq_zero {G : Type*} [CommGroup G]
    {x : MonoidAlgebra ℤ G} (hx : (2 : MonoidAlgebra ℤ G) * x = 0) : x = 0 := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro g
  have hx' : (2 : ℤ) • x = 0 := by simpa [zsmul_eq_mul] using hx
  have h := congrArg (fun y : MonoidAlgebra ℤ G ↦ y.coeff g) hx'
  rw [MonoidAlgebra.coeff_smul_apply] at h
  change (2 : ℤ) * x.coeff g = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- The exact integral odd representative produced by a dyadic normalization.
The correction by a norm element is explicit, and the new representative is
odd already over `ℤ`, not merely after scalar extension. -/
theorem exists_integral_odd_normalized_rep
    {G : Type*} [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) {n : ℕ} (hn : 2 ≤ n)
    (Θ : MonoidAlgebra ℤ G) (δ : minusGroupRing ℤ_[2] G c)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] G c) ^ (n - 1) =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ)) :
    ∃ ε ξ a : MonoidAlgebra ℤ G,
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ ∧
      ξ = ((1 - MonoidAlgebra.of ℤ G c) * ε) * (2 : MonoidAlgebra ℤ G) ^ (n - 2) ∧
      ξ = Θ + (1 + MonoidAlgebra.of ℤ G c) * a ∧
      (1 + MonoidAlgebra.of ℤ G c) * ξ = 0 := by
  let cR : MonoidAlgebra ℤ G := MonoidAlgebra.of ℤ G c
  let I : Ideal (MonoidAlgebra ℤ G) :=
    Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}
  have hcR : cR * cR = 1 := by
    dsimp [cR]
    rw [← map_mul, hc2, map_one]
  have hc_single : cR + 1 = MonoidAlgebra.single c (1 : ℤ) + 1 := by
    simp [cR, MonoidAlgebra.of_apply]
  have hδ' : δ * (2 : minusGroupRing ℤ_[2] G c) ^ (n - 1) =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c (Ideal.Quotient.mk I Θ) := by
    simpa [I] using hδ
  obtain ⟨ε, hε, hnorm⟩ := exists_integral_groupRing_of_mul_two_pow hc2 hc1 (n - 1)
    Θ δ hδ'
  let ξ : MonoidAlgebra ℤ G := (1 - cR) * ε * (2 : MonoidAlgebra ℤ G) ^ (n - 2)
  let cB : minusGroupRing ℤ G c := Ideal.Quotient.mk I cR
  have hcB : cB = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    change Ideal.Quotient.mk I cR + 1 = 0
    rw [← map_one (Ideal.Quotient.mk I), ← map_add]
    apply Ideal.Quotient.eq_zero_iff_mem.2
    rw [hc_single]
    exact Ideal.subset_span rfl
  have hnorm' : Ideal.Quotient.mk I (ε * (2 : MonoidAlgebra ℤ G) ^ (n - 1)) =
      Ideal.Quotient.mk I Θ := hnorm
  have hξq : Ideal.Quotient.mk I ξ = Ideal.Quotient.mk I Θ := by
    have hpow : (2 : minusGroupRing ℤ G c) ^ (n - 1) =
        2 * (2 : minusGroupRing ℤ G c) ^ (n - 2) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
      ring
    calc
      Ideal.Quotient.mk I ξ = (1 - cB) * Ideal.Quotient.mk I ε *
          (2 : minusGroupRing ℤ G c) ^ (n - 2) := by
        simp only [ξ, map_mul, map_sub, map_one, map_pow, map_ofNat, cB]
      _ = (2 * Ideal.Quotient.mk I ε) * (2 : minusGroupRing ℤ G c) ^ (n - 2) := by
        rw [show 1 - cB = 2 by rw [hcB]; ring]
      _ = Ideal.Quotient.mk I ε * (2 * (2 : minusGroupRing ℤ G c) ^ (n - 2)) := by
        ring
      _ = Ideal.Quotient.mk I ε * (2 : minusGroupRing ℤ G c) ^ (n - 1) := by rw [hpow]
      _ = Ideal.Quotient.mk I Θ := by
        simpa only [map_mul, map_pow, map_ofNat] using hnorm'
  have hξanti : (1 + cR) * ξ = 0 := by
    have hzero : (1 + cR) * (1 - cR) = 0 := by
      calc
        (1 + cR) * (1 - cR) = 1 - cR * cR := by ring
        _ = 0 := by rw [hcR]; ring
    dsimp [ξ]
    calc
      (1 + cR) * ((1 - cR) * ε * (2 : MonoidAlgebra ℤ G) ^ (n - 2)) =
          ((1 + cR) * (1 - cR)) * ε * (2 : MonoidAlgebra ℤ G) ^ (n - 2) := by ring
      _ = 0 := by rw [hzero]; ring
  have hξq' : ξ - Θ ∈ I := (Ideal.Quotient.eq).mp hξq
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hξq'
  have hcorrection : ξ = Θ + (1 + cR) * a := by
    calc
      ξ = (ξ - Θ) + Θ := by ring
      _ = (cR + 1) * a + Θ := by rw [ha, ← hc_single]
      _ = Θ + (1 + cR) * a := by ring
  refine ⟨ε, ξ, a, ?_, ?_, hcorrection, ?_⟩
  · simpa [I] using hε
  · rfl
  · exact hξanti

/-- If the original integral Stickelberger word is odd, the norm correction in
`exists_integral_odd_normalized_rep` vanishes.  Thus the precise integral
normalization required by the coefficient bridge follows, rather than being
postulated or inferred merely from a quotient equality. -/
theorem exists_exact_integral_normalization_of_odd
    {G : Type*} [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) {n : ℕ} (hn : 2 ≤ n)
    (Θ : MonoidAlgebra ℤ G) (δ : minusGroupRing ℤ_[2] G c)
    (hΘodd : (1 + MonoidAlgebra.of ℤ G c) * Θ = 0)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] G c) ^ (n - 1) =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ)) :
    ∃ ε : MonoidAlgebra ℤ G,
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ ∧
      ((1 - MonoidAlgebra.of ℤ G c) * ε) * (2 : MonoidAlgebra ℤ G) ^ (n - 2) = Θ := by
  let cR : MonoidAlgebra ℤ G := MonoidAlgebra.of ℤ G c
  obtain ⟨ε, ξ, a, hε, hξ, hcorrection, hξanti⟩ :=
    exists_integral_odd_normalized_rep hc2 hc1 hn Θ δ hδ
  have hcR : cR * cR = 1 := by
    dsimp [cR]
    rw [← map_mul, hc2, map_one]
  have hΘodd' : (1 + cR) * Θ = 0 := hΘodd
  have hd : ξ - Θ = (1 + cR) * a := by rw [hcorrection]; ring
  have hsquare : (1 + cR) * (1 + cR) = 2 * (1 + cR) := by
    calc
      (1 + cR) * (1 + cR) = 1 + 2 * cR + cR * cR := by ring
      _ = 2 * (1 + cR) := by rw [hcR]; ring
  have hz : (2 : MonoidAlgebra ℤ G) * (ξ - Θ) = 0 := by
    calc
      (2 : MonoidAlgebra ℤ G) * (ξ - Θ) = 2 * ((1 + cR) * a) := by rw [hd]
      _ = ((1 + cR) * (1 + cR)) * a := by rw [hsquare]; ring
      _ = (1 + cR) * ((1 + cR) * a) := by ring
      _ = (1 + cR) * (ξ - Θ) := by rw [← hd]
      _ = 0 := by rw [mul_sub, hξanti, hΘodd', sub_zero]
  have hξΘ : ξ = Θ := by
    have := eq_zero_of_two_mul_eq_zero hz
    exact sub_eq_zero.mp this
  exact ⟨ε, hε, by simpa [cR] using hξ.symm.trans hξΘ⟩

#print axioms exists_integral_odd_normalized_rep
#print axioms exists_exact_integral_normalization_of_odd

end DKSW.IntegralLift


namespace DKSW.IntegralLift

open New.BrumerStark

/-- Base change from the integral minus ring to the dyadic minus ring is
injective: it is just `Int.cast` on every explicit orbit-basis coordinate. -/
theorem minusGroupRingMap_intCast_injective
    {G : Type*} [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) :
    Function.Injective (minusGroupRingMap (Int.castRingHom ℤ_[2]) c :
      minusGroupRing ℤ G c → minusGroupRing ℤ_[2] G c) := by
  intro x y hxy
  let bZ := minusGroupRingBasis ℤ G hc2 hc1
  let b₂ := minusGroupRingBasis ℤ_[2] G hc2 hc1
  letI : Fintype (G ⧸ Subgroup.zpowers c) := Fintype.ofFinite _
  apply bZ.ext_elem
  intro q
  have h := congrArg (fun z : minusGroupRing ℤ_[2] G c ↦ b₂.repr z q) hxy
  rw [minusGroupRingMap_repr, minusGroupRingMap_repr] at h
  exact (PadicInt.intCast_eq _ _).mp h

/-- Two integral representatives of the same minus class have the same honest
integral `(1-c)` action. -/
theorem one_sub_conj_eq_of_mk_eq
    {G : Type*} [CommGroup G] {c : G} (hc2 : c * c = 1) {x y : MonoidAlgebra ℤ G}
    (hxy : Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) x =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) y) :
    (1 - MonoidAlgebra.of ℤ G c) * x = (1 - MonoidAlgebra.of ℤ G c) * y := by
  let cR : MonoidAlgebra ℤ G := MonoidAlgebra.of ℤ G c
  have hcR : cR * cR = 1 := by
    dsimp [cR]
    rw [← map_mul, hc2, map_one]
  have hc : cR + 1 = MonoidAlgebra.single c (1 : ℤ) + 1 := by
    simp [cR, MonoidAlgebra.of_apply]
  have hmem : x - y ∈ Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1} :=
    (Ideal.Quotient.eq).mp hxy
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hmem
  have hd : x - y = (cR + 1) * a := by rw [ha, hc]
  calc
    (1 - cR) * x = (1 - cR) * y + (1 - cR) * (x - y) := by ring
    _ = (1 - cR) * y + (1 - cR) * ((cR + 1) * a) := by rw [hd]
    _ = (1 - cR) * y := by
      have hz : (1 - cR) * (cR + 1) = 0 := by
        calc
          (1 - cR) * (cR + 1) = 1 - cR * cR := by ring
          _ = 0 := by rw [hcR]; ring
      rw [← mul_assoc, hz, zero_mul, add_zero]

/-- A chosen integral lift is interchangeable with the lift produced by the
exact normalization theorem, even at the later `(1-c)` equation. -/
theorem exact_integral_normalization_of_odd_of_map
    {G : Type*} [CommGroup G] [Finite G]
    {c : G} (hc2 : c * c = 1) (hc1 : c ≠ 1) {n : ℕ} (hn : 2 ≤ n)
    (Θ ε : MonoidAlgebra ℤ G) (δ : minusGroupRing ℤ_[2] G c)
    (hΘodd : (1 + MonoidAlgebra.of ℤ G c) * Θ = 0)
    (hδ : δ * (2 : minusGroupRing ℤ_[2] G c) ^ (n - 1) =
      minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) Θ))
    (hε : minusGroupRingMap (Int.castRingHom ℤ_[2]) c
        (Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε) = δ) :
    ((1 - MonoidAlgebra.of ℤ G c) * ε) * (2 : MonoidAlgebra ℤ G) ^ (n - 2) = Θ := by
  obtain ⟨ε', hε', hnorm'⟩ := exists_exact_integral_normalization_of_odd
    hc2 hc1 hn Θ δ hΘodd hδ
  have hmk : Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε =
      Ideal.Quotient.mk (Ideal.span {MonoidAlgebra.single c (1 : ℤ) + 1}) ε' := by
    apply minusGroupRingMap_intCast_injective hc2 hc1
    rw [hε, hε']
  rw [one_sub_conj_eq_of_mk_eq hc2 hmk]
  exact hnorm'

#print axioms minusGroupRingMap_intCast_injective
#print axioms one_sub_conj_eq_of_mk_eq
#print axioms exact_integral_normalization_of_odd_of_map

end DKSW.IntegralLift
