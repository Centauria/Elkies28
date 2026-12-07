import DirectFinalProof
import ClassRankMatrix
import K28Cubic
import K28OrdinaryPresentation
import K28UniversalPrincipalRelations
import K28RawPrincipalRelations
import K28LiteralRowKernelCriterion

set_option maxRecDepth 1000000

/-!
Semantics connecting the literal retained integer matrix to the genuine
ordinary class-group map. This file deliberately proves no generation or
kernel-exactness assertion. Those require the actual global prime and row
producers. In particular, the implication from integral relations to their
mod-two images is one-way.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28OrdinarySemanticCompat

noncomputable section

/-- The genuine ordinary ideal-class group of the K28 maximal order. -/
abbrev OrdinaryClassGroup :=
  Additive (ClassGroup (NumberField.RingOfIntegers K28Cubic.K))

/-- The ordinary class of any height-one prime of the genuine maximal order. -/
noncomputable def ordinaryClassOfPrime
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) : OrdinaryClassGroup :=
  Additive.ofMul v.classGroupMk

/-- The ordinary classes attached to a literal retained-prime family. -/
noncomputable def ordinaryClass
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    Fin 92638 → OrdinaryClassGroup :=
  fun j => ordinaryClassOfPrime (prime j)

/-- The integral free-class map on all 92,638 retained columns. -/
noncomputable def ordinaryPi
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    (Fin 92638 → ℤ) →ₗ[ℤ] OrdinaryClassGroup :=
  ∑ j, (LinearMap.proj j).smulRight (ordinaryClass prime j)

lemma ordinaryPi_apply
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (x : Fin 92638 → ℤ) :
    ordinaryPi prime x = ∑ j, x j • ordinaryClass prime j := by
  simp [ordinaryPi]

/-- Reduce an integral coefficient vector to the literal mod-two vector. -/
def rawRowModTwo (x : Fin 92638 → ℤ) : Fin 92638 → ZMod 2 :=
  fun j => (x j : ZMod 2)

/-- The same reduction, packaged as an additive homomorphism. -/
def rawRowModTwoHom : (Fin 92638 → ℤ) →+ (Fin 92638 → ZMod 2) where
  toFun := rawRowModTwo
  map_zero' := rfl
  map_add' x y := by
    funext j
    simp [rawRowModTwo]

/-- The direct mod-two free-class map, before imposing any relation exactness. -/
noncomputable def ordinaryPiModTwo
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    (Fin 92638 → ZMod 2) →ₗ[ZMod 2]
      (OrdinaryClassGroup ⧸ (TwoRankQuotient.twoMap OrdinaryClassGroup).range) :=
  Fintype.linearCombination (ZMod 2)
    (fun j => ClassRankMatrix.modTwoQuot OrdinaryClassGroup (ordinaryClass prime j))

lemma ordinaryPiModTwo_apply
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (x : Fin 92638 → ZMod 2) :
    ordinaryPiModTwo prime x =
      ∑ j, x j • ClassRankMatrix.modTwoQuot OrdinaryClassGroup (ordinaryClass prime j) := by
  simp [ordinaryPiModTwo, Fintype.linearCombination_apply]

/-- Surjectivity of the direct free-class map is exactly ordinary generation
modulo squares. This is an equivalence, not an assertion of generation. -/
theorem surjective_ordinaryPiModTwo_iff_twoSpan
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K)) :
    Function.Surjective (ordinaryPiModTwo prime) ↔
      F2Duality.twoSpan OrdinaryClassGroup (Set.range (ordinaryClass prime)) = ⊤ := by
  let q : OrdinaryClassGroup →+
      (OrdinaryClassGroup ⧸ (TwoRankQuotient.twoMap OrdinaryClassGroup).range) :=
    ClassRankMatrix.modTwoQuot OrdinaryClassGroup
  let f : Fin 92638 →
      (OrdinaryClassGroup ⧸ (TwoRankQuotient.twoMap OrdinaryClassGroup).range) :=
    fun j => q (ordinaryClass prime j)
  have hspan_iff : Submodule.span (ZMod 2) (Set.range f) = ⊤ ↔
      Function.Surjective (ordinaryPiModTwo prime) := by
    rw [← LinearMap.range_eq_top]
    rw [ordinaryPiModTwo, Fintype.range_linearCombination]
  rw [← hspan_iff]
  constructor
  · intro hspan
    rw [F2Duality.twoSpan_eq_top_iff_forall_char]
    intro χ hχ
    let χq : (OrdinaryClassGroup ⧸
        (TwoRankQuotient.twoMap OrdinaryClassGroup).range) →+ ZMod 2 :=
      QuotientAddGroup.lift (TwoRankQuotient.twoMap OrdinaryClassGroup).range χ (by
        rintro _ ⟨z, rfl⟩
        change χ ((2 : ℕ) • z) = 0
        rw [map_nsmul, nsmul_eq_mul]
        exact mul_eq_zero.mpr (Or.inl (by decide : (2 : ZMod 2) = 0)))
    let χl := χq.toZModLinearMap 2
    have hker : LinearMap.ker χl = ⊤ := by
      apply top_unique
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      change χq (q (ordinaryClass prime j)) = 0
      exact hχ (ordinaryClass prime j) ⟨j, rfl⟩
    have hzero : χl = 0 := by
      ext y
      have hy : y ∈ LinearMap.ker χl := by rw [hker]; trivial
      exact hy
    ext x
    have hx := LinearMap.congr_fun hzero (q x)
    exact hx
  · intro hgen
    exact ClassRankMatrix.span_range_modTwoQuot_eq_top_of_twoSpan
      OrdinaryClassGroup (ordinaryClass prime) hgen

/-- On an integral vector, the direct mod-two class map is just reduction of
`ordinaryPi`. This is the semantic compatibility needed by the CSR bridge. -/
theorem ordinaryPiModTwo_rawRow
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (x : Fin 92638 → ℤ) :
    ordinaryPiModTwo prime (rawRowModTwo x) =
      ClassRankMatrix.modTwoQuot OrdinaryClassGroup (ordinaryPi prime x) := by
  rw [ordinaryPiModTwo_apply, ordinaryPi_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [rawRowModTwo, map_zsmul, Int.cast_smul_eq_zsmul]

/-- An actual integral ordinary relation gives a relation of its mod-two image.
No converse is asserted: such a converse would confuse the induced `F2` kernel
with the integral kernel. -/
theorem ordinaryPiModTwo_eq_zero_of_mem_integral_ker
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    {x : Fin 92638 → ℤ} (hx : x ∈ LinearMap.ker (ordinaryPi prime)) :
    ordinaryPiModTwo prime (rawRowModTwo x) = 0 := by
  rw [ordinaryPiModTwo_rawRow]
  change ordinaryPi prime x = 0 at hx
  rw [hx, map_zero]

/-- The reduced vector of a literal CSR row is definitionally the corresponding
row of the stored matrix's mod-two map. -/
lemma rawRowModTwo_fullData_row (i : Fin 149155) :
    rawRowModTwo (FullData.A.row i) =
      (FullData.A.map (Int.castRingHom (ZMod 2))).row i := by
  rfl

/-- The literal `F2` relation lattice generated by all reduced raw rows. -/
def fullDataModTwoRelations : Submodule (ZMod 2) (Fin 92638 → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun i : Fin 149155 => rawRowModTwoHom (FullData.A i)))

/-- The literal `F2` relation lattice is also the row span of the stored
mod-two matrix. -/
lemma fullDataModTwoRelations_eq_matrix_rowSpan :
    fullDataModTwoRelations = Submodule.span (ZMod 2)
      (Set.range (FullData.A.map (Int.castRingHom (ZMod 2))).row) := by
  unfold fullDataModTwoRelations
  congr 1

/-- Reduction sends the integral row lattice into the literal `F2` relation
lattice. This lemma is membership-based and requires no class semantics. -/
lemma rawRowModTwoHom_mem_fullDataModTwoRelations_of_mem_integral_span
    {x : Fin 92638 → ℤ} (hx : x ∈ Submodule.span ℤ (Set.range FullData.A)) :
    rawRowModTwoHom x ∈ fullDataModTwoRelations := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y hx hy ihx ihy =>
      simpa using fullDataModTwoRelations.add_mem ihx ihy
  | smul a x hx ih =>
      simpa only [map_zsmul, Int.cast_smul_eq_zsmul] using
        fullDataModTwoRelations.smul_mem (a : ZMod 2) ih

/-- Row-level integral semantics, expressed directly with the literal matrix and
induced mod-two map. -/
theorem ordinaryPiModTwo_fullData_row_of_mem_integral_ker
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (i : Fin 149155) (hi : FullData.A.row i ∈ LinearMap.ker (ordinaryPi prime)) :
    ordinaryPiModTwo prime ((FullData.A.map (Int.castRingHom (ZMod 2))).row i) = 0 := by
  rw [← rawRowModTwo_fullData_row]
  exact ordinaryPiModTwo_eq_zero_of_mem_integral_ker prime hi

/-- **Integral exactness induces mod-two kernel exactness.** Under integral
surjectivity and exactness of the literal integral row lattice, the reduced
rows generate the entire kernel of the induced `F2` class map. Neither missing
hypothesis is asserted for K28 here. In particular, this theorem is not a
converse to the one-way row conversion above, nor a proof of integral
exactness from mod-two rank data. -/
theorem fullDataModTwoRelations_eq_ker_of_integral_exact
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (hpi : Function.Surjective (ordinaryPi prime))
    (hexact : Submodule.span ℤ (Set.range FullData.A) =
      LinearMap.ker (ordinaryPi prime)) :
    fullDataModTwoRelations = LinearMap.ker (ordinaryPiModTwo prime) := by
  apply le_antisymm
  · rw [fullDataModTwoRelations, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    apply ordinaryPiModTwo_eq_zero_of_mem_integral_ker
    rw [← hexact]
    exact Submodule.subset_span ⟨i, rfl⟩
  · intro x hx
    change ordinaryPiModTwo prime x = 0 at hx
    let y : Fin 92638 → ℤ := fun j => ((x j).val : ℤ)
    have hy : rawRowModTwoHom y = x := by
      funext j
      exact ZMod.intCast_zmod_cast (x j)
    have hq : ClassRankMatrix.modTwoQuot OrdinaryClassGroup (ordinaryPi prime y) = 0 := by
      rw [← ordinaryPiModTwo_rawRow]
      change ordinaryPiModTwo prime (rawRowModTwoHom y) = 0
      rw [hy]
      exact hx
    have hdouble : ordinaryPi prime y ∈
        (TwoRankQuotient.twoMap OrdinaryClassGroup).range := by
      rw [ClassRankMatrix.modTwoQuot, ← AddMonoidHom.mem_ker,
        QuotientAddGroup.ker_mk'] at hq
      exact hq
    obtain ⟨z, hz⟩ := hdouble
    change (2 : ℕ) • z = ordinaryPi prime y at hz
    obtain ⟨w, hw⟩ := hpi z
    have hvker : y - (2 : ℕ) • w ∈ LinearMap.ker (ordinaryPi prime) := by
      change ordinaryPi prime (y - (2 : ℕ) • w) = 0
      rw [map_sub, map_nsmul, hw, ← hz, sub_self]
    have hvspan : y - (2 : ℕ) • w ∈ Submodule.span ℤ (Set.range FullData.A) := by
      rw [hexact]
      exact hvker
    have hm := rawRowModTwoHom_mem_fullDataModTwoRelations_of_mem_integral_span hvspan
    have heq : rawRowModTwoHom (y - (2 : ℕ) • w) = x := by
      rw [map_sub, map_nsmul, hy]
      have hzero : (2 : ℕ) • rawRowModTwoHom w = 0 := by
        funext j
        change (2 : ℕ) • rawRowModTwoHom w j = 0
        rw [nsmul_eq_mul]
        exact mul_eq_zero.mpr (Or.inl (by decide : (2 : ZMod 2) = 0))
      rw [hzero, sub_zero]
    rw [heq] at hm
    exact hm

/-- A generation-free rank consequence of actual all-row integral semantics:
the mod-two span of the retained ordinary classes has dimension at most 20.
This is a statement about `LinearMap.range`, not yet about the whole ordinary
class group. Whole-group generation must be supplied separately. -/
theorem finrank_range_ordinaryPiModTwo_le_twenty_of_raw_relations
    (prime : Fin 92638 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (hrows : ∀ i, ordinaryPi prime (FullData.A i) = 0) :
    Module.finrank (ZMod 2) (LinearMap.range (ordinaryPiModTwo prime)) ≤ 20 := by
  have hle : fullDataModTwoRelations ≤ LinearMap.ker (ordinaryPiModTwo prime) := by
    rw [fullDataModTwoRelations, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ordinaryPiModTwo_eq_zero_of_mem_integral_ker prime (hrows i)
  have hrowrank : (FullData.A.map (Int.castRingHom (ZMod 2))).rank =
      Module.finrank (ZMod 2) fullDataModTwoRelations := by
    rw [fullDataModTwoRelations_eq_matrix_rowSpan, ← Matrix.rank_eq_finrank_span_row]
  have hker : 92618 ≤ Module.finrank (ZMod 2)
      (LinearMap.ker (ordinaryPiModTwo prime)) := by
    calc
      92618 ≤ (FullData.A.map (Int.castRingHom (ZMod 2))).rank :=
        Elkies28.FinalProof.rank_ge_92618
      _ = Module.finrank (ZMod 2) fullDataModTwoRelations := hrowrank
      _ ≤ Module.finrank (ZMod 2) (LinearMap.ker (ordinaryPiModTwo prime)) :=
        Submodule.finrank_mono hle
  have hdecomp := LinearMap.finrank_range_add_finrank_ker (ordinaryPiModTwo prime)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdecomp
  omega

/-- In this compatible import layer the parameterized class family is
literally the accepted producer's family on `ordinaryPrime`. -/
theorem produced_ordinaryClass_eq_rankBridgeClass :
    ordinaryClass Elkies28.K28OrdinaryPresentation.ordinaryPrime =
      Elkies28.K28OrdinaryPresentation.ordinaryClass := rfl

/-- The parameterized integral presentation is literally the produced map. -/
theorem produced_ordinaryPi_eq_rankBridgePi :
    ordinaryPi Elkies28.K28OrdinaryPresentation.ordinaryPrime =
      Elkies28.K28OrdinaryPresentation.ordinaryPi := rfl

/-- Principal-relation semantics applies to the actual produced family, in the
same environment as the mod-two and integral-rank semantics. -/
theorem produced_ordinaryPi_eq_finitePi :
    Elkies28.K28UniversalPrincipalRelations.finitePi
      Elkies28.K28OrdinaryPresentation.ordinaryPrime =
      Elkies28.K28OrdinaryPresentation.ordinaryPi := by
  exact Elkies28.K28UniversalPrincipalRelations.finitePi_eq_proj
    Elkies28.K28OrdinaryPresentation.ordinaryPrime

/-- Exact generation target for the direct mod-two map of the produced primes. -/
theorem produced_surjective_ordinaryPiModTwo_iff_twoSpan :
    Function.Surjective (ordinaryPiModTwo
      Elkies28.K28OrdinaryPresentation.ordinaryPrime) ↔
    F2Duality.twoSpan (Additive (ClassGroup (𝓞 K28Cubic.K)))
      (Set.range Elkies28.K28OrdinaryPresentation.ordinaryClass) = ⊤ := by
  exact surjective_ordinaryPiModTwo_iff_twoSpan
    Elkies28.K28OrdinaryPresentation.ordinaryPrime

/-- Actual integral relations, once supplied by their factorization proofs,
have exactly the expected mod-two consequence on the literal FullData rows. -/
theorem produced_ordinaryPiModTwo_fullData_row_of_mem_integral_ker
    (i : Fin 149155)
    (hi : FullData.A.row i ∈ LinearMap.ker
      Elkies28.K28OrdinaryPresentation.ordinaryPi) :
    ordinaryPiModTwo Elkies28.K28OrdinaryPresentation.ordinaryPrime
      ((FullData.A.map (Int.castRingHom (ZMod 2))).row i) = 0 := by
  have hi' : FullData.A.row i ∈ LinearMap.ker
      (ordinaryPi Elkies28.K28OrdinaryPresentation.ordinaryPrime) := by
    rwa [produced_ordinaryPi_eq_rankBridgePi]
  exact ordinaryPiModTwo_fullData_row_of_mem_integral_ker
    Elkies28.K28OrdinaryPresentation.ordinaryPrime i hi'

/-- The retained-matrix rank consequence, stated directly against the produced
ordinary map. Its premise is deliberately the still-separate all-row producer. -/
theorem produced_finrank_range_le_twenty_of_raw_relations
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0) :
    Module.finrank (ZMod 2) (LinearMap.range (ordinaryPiModTwo
      Elkies28.K28OrdinaryPresentation.ordinaryPrime)) ≤ 20 := by
  have hrows' : ∀ i, ordinaryPi Elkies28.K28OrdinaryPresentation.ordinaryPrime
      (FullData.A i) = 0 := by
    intro i
    rw [produced_ordinaryPi_eq_rankBridgePi]
    exact hrows i
  exact finrank_range_ordinaryPiModTwo_le_twenty_of_raw_relations
    Elkies28.K28OrdinaryPresentation.ordinaryPrime hrows'

/-- The retained-prime index is the accepted raw zero-column projection,
pointwise and definitionally. -/
theorem produced_ordinaryPrime_eq_rawPrime_keep (j : Fin 92638) :
    Elkies28.K28OrdinaryPresentation.ordinaryPrime j =
      Elkies28.K28OrdinaryPresentation.rawPrime (FullData.keep j) := rfl

/-- The universal map on a finite exponent vector computes the actual produced
ordinary map; no injectivity or support hypothesis is needed for this equality. -/
theorem produced_universalPi_finiteExponents (row : Fin 92638 → ℤ) :
    Elkies28.K28UniversalPrincipalRelations.universalPi
      (Elkies28.K28UniversalPrincipalRelations.finiteExponents
        Elkies28.K28OrdinaryPresentation.ordinaryPrime row) =
    Elkies28.K28OrdinaryPresentation.ordinaryPi row := by
  rw [Elkies28.K28UniversalPrincipalRelations.universalPi_finiteExponents,
    produced_ordinaryPi_eq_finitePi]

/-- An explicit identification of a principal ideal's complete exponent vector
with a retained row proves precisely that row's produced ordinary relation. -/
theorem produced_ordinaryPi_eq_zero_of_principalExponents_eq
    (row : Fin 92638 → ℤ) (x : K28Cubic.Kˣ)
    (h : Elkies28.K28UniversalPrincipalRelations.principalExponents
      (R := 𝓞 K28Cubic.K) x =
      Elkies28.K28UniversalPrincipalRelations.finiteExponents
        Elkies28.K28OrdinaryPresentation.ordinaryPrime row) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi row = 0 := by
  rw [← produced_ordinaryPi_eq_finitePi]
  exact Elkies28.K28UniversalPrincipalRelations.finitePi_eq_zero_of_principalExponents_eq
    Elkies28.K28OrdinaryPresentation.ordinaryPrime row x h

/-- The raw relation generator `a+b*rawAlpha` specializes directly to the
produced ordinary map. This deliberately uses raw, not scaledRaw, exponents. -/
theorem produced_raw_row_mem_ker
    (row : Fin 92638 → ℤ) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hrow : Elkies28.K28RawPrincipalRelations.rawPrincipalExponents a b hab =
      Elkies28.K28UniversalPrincipalRelations.finiteExponents
        Elkies28.K28OrdinaryPresentation.ordinaryPrime row) :
    row ∈ LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi := by
  change Elkies28.K28OrdinaryPresentation.ordinaryPi row = 0
  rw [← produced_ordinaryPi_eq_finitePi]
  exact Elkies28.K28RawPrincipalRelations.raw_row_mem_ker_finitePi
    Elkies28.K28OrdinaryPresentation.ordinaryPrime row a b hab hrow

/-- A prime-power factorization of the literal raw principal ideal is enough
for the corresponding row of the actual produced ordinary presentation. -/
theorem produced_raw_row_mem_ker_of_factorization
    (row : Fin 92638 → ℤ) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hfac : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (Elkies28.K28RawPrincipalRelations.rawElement a b) =
      (Elkies28.K28UniversalPrincipalRelations.finiteExponents
        Elkies28.K28OrdinaryPresentation.ordinaryPrime row).prod
        (fun v n => (v.asIdeal : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ n)) :
    row ∈ LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi := by
  change Elkies28.K28OrdinaryPresentation.ordinaryPi row = 0
  rw [← produced_ordinaryPi_eq_finitePi]
  exact Elkies28.K28RawPrincipalRelations.raw_row_mem_ker_finitePi_of_factorization
    Elkies28.K28OrdinaryPresentation.ordinaryPrime row a b hab hfac

/-- The equivalent fractional-ideal prime-power factorization entry point.
This is the exact semantic certificate required from scalar and nonscalar rows. -/
theorem produced_ordinaryPi_eq_zero_of_factorization
    (row : Fin 92638 → ℤ) (x : K28Cubic.Kˣ)
    (h : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (x : K28Cubic.K) =
      (Elkies28.K28UniversalPrincipalRelations.finiteExponents
        Elkies28.K28OrdinaryPresentation.ordinaryPrime row).prod
        (fun v n => (v.asIdeal : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ n)) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi row = 0 := by
  apply produced_ordinaryPi_eq_zero_of_principalExponents_eq row x
  exact Elkies28.K28UniversalPrincipalRelations.principalExponents_eq_of_factorization
    x _ h

/-- The accepted literal integral-kernel criterion, with the actual produced
ordinary map. Its row and integral-surjection inputs remain explicitly open. -/
theorem produced_literal_kernel_criterion
    (hrows : ∀ i, Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A i) = 0)
    (hpi : Function.Surjective Elkies28.K28OrdinaryPresentation.ordinaryPi) :
    Elkies28.K28IntegralKernelObstruction.fullMatrixRelations =
      LinearMap.ker Elkies28.K28OrdinaryPresentation.ordinaryPi ↔
    Nat.card ((Elkies28.K28IntegralKernelObstruction.OrdinaryCoordinates) ⧸
      Elkies28.K28IntegralKernelObstruction.fullMatrixRelations) =
    Nat.card Elkies28.K28IntegralKernelObstruction.OrdinaryClassGroup28 := by
  exact Elkies28.K28IntegralKernelObstruction.literal_fullMatrix_kernel_eq_ker_iff_class_card
    Elkies28.K28OrdinaryPresentation.ordinaryPi hrows hpi

#print sig produced_ordinaryClass_eq_rankBridgeClass
#print sig produced_ordinaryPi_eq_rankBridgePi
#print sig produced_ordinaryPi_eq_finitePi
#print sig produced_surjective_ordinaryPiModTwo_iff_twoSpan
#print sig produced_ordinaryPiModTwo_fullData_row_of_mem_integral_ker
#print sig produced_finrank_range_le_twenty_of_raw_relations
#print axioms produced_ordinaryClass_eq_rankBridgeClass
#print axioms produced_ordinaryPi_eq_rankBridgePi
#print axioms produced_ordinaryPi_eq_finitePi
#print axioms produced_surjective_ordinaryPiModTwo_iff_twoSpan
#print axioms produced_ordinaryPiModTwo_fullData_row_of_mem_integral_ker
#print axioms produced_finrank_range_le_twenty_of_raw_relations
#print sig produced_ordinaryPrime_eq_rawPrime_keep
#print sig produced_universalPi_finiteExponents
#print sig produced_ordinaryPi_eq_zero_of_principalExponents_eq
#print sig produced_raw_row_mem_ker
#print sig produced_raw_row_mem_ker_of_factorization
#print sig produced_ordinaryPi_eq_zero_of_factorization
#print sig produced_literal_kernel_criterion
#print axioms produced_ordinaryPrime_eq_rawPrime_keep
#print axioms produced_universalPi_finiteExponents
#print axioms produced_ordinaryPi_eq_zero_of_principalExponents_eq
#print axioms produced_raw_row_mem_ker
#print axioms produced_raw_row_mem_ker_of_factorization
#print axioms produced_ordinaryPi_eq_zero_of_factorization
#print axioms produced_literal_kernel_criterion

#print sig ordinaryClassOfPrime
#print sig ordinaryClass
#print sig ordinaryPi
#print sig ordinaryPiModTwo
#print sig surjective_ordinaryPiModTwo_iff_twoSpan
#print sig ordinaryPiModTwo_rawRow
#print sig fullDataModTwoRelations_eq_matrix_rowSpan
#print sig fullDataModTwoRelations_eq_ker_of_integral_exact
#print sig finrank_range_ordinaryPiModTwo_le_twenty_of_raw_relations
#print axioms ordinaryPi_apply
#print axioms ordinaryPiModTwo_apply
#print axioms surjective_ordinaryPiModTwo_iff_twoSpan
#print axioms ordinaryPiModTwo_rawRow
#print axioms ordinaryPiModTwo_eq_zero_of_mem_integral_ker
#print axioms rawRowModTwo_fullData_row
#print axioms fullDataModTwoRelations_eq_matrix_rowSpan
#print axioms rawRowModTwoHom_mem_fullDataModTwoRelations_of_mem_integral_span
#print axioms ordinaryPiModTwo_fullData_row_of_mem_integral_ker
#print axioms fullDataModTwoRelations_eq_ker_of_integral_exact
#print axioms finrank_range_ordinaryPiModTwo_le_twenty_of_raw_relations
#print axioms Elkies28.FinalProof.rank_ge_92618

end
end Elkies28.K28OrdinarySemanticCompat
