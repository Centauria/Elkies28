/-
Elkies28 / swarm smx41rtfi, member m3, direction B (local-condition rank matrix).

All content below is kernel-checked. Statement inventory:

* `ker_evalFamily`, `evalFamily`: the common kernel of a family of 𝔽₂-linear
  functionals is the kernel of a single evaluation map.
* `finrank_commonKernel_add_finrank_range`: the dimension-matrix identity
  `dim (⋂ᵢ ker φᵢ) + dim (range (evalFamily φ)) = dim M`.
  The surviving dimension is `dim M - RANK`, never `dim M - #{functionals}`.
* `blockSum`, `blockSum_surjective`, `finrank_ker_blockSum`: for a block system
  `π : Ω → κ` with nonempty blocks, the block sums have full row rank `#κ`, so the
  common kernel has dimension `#Ω - #κ`.
* `piBlocks : Fin 26 → Fin 12` has the Elkies28 bad-prime shape (twelve rational
  primes, ten with two places above and two — 3 and 5 — with three, total 26).
  `finrank_ker_piBlocks : finrank (ker (blockSum piBlocks)) = 14` and
  `finrank_range_piBlocks : ⋯ = 12`: fourteen place parities survive, not zero.
* `rank_lt_places`, `ker_ne_zero`: the invalid-sample guards. Twelve independent
  conditions act among twenty-six places; the naive "one place, one condition"
  count (which would give kernel 0) is refuted by computation.
* `dimension_matrix_piBlocks`: 14 + 12 = 26.

Nothing here mentions `NormRestrictedSelmer` or any actual local Selmer condition:
the block system is a combinatorial model of the norm-parity conditions, and the
interface hypothesis identifying it with the real norm-parity system is named in
`readme.md`, not discharged.
-/
import Mathlib

open Module

namespace Elkies28.LocalRank

/-! ## 1. The dimension-matrix theorem -/

section DimMatrix

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M] {ι : Type*}

/-- The evaluation map of a family of functionals. -/
noncomputable def evalFamily (φ : ι → (M →ₗ[K] K)) : M →ₗ[K] (ι → K) where
  toFun m i := φ i m
  map_add' m n := by funext i; exact map_add (φ i) m n
  map_smul' c m := by funext i; exact map_smul (φ i) c m

@[simp] lemma evalFamily_apply (φ : ι → (M →ₗ[K] K)) (m : M) (i : ι) :
    evalFamily φ m i = φ i m := rfl

/-- The common kernel of the family is the kernel of the evaluation map. -/
theorem ker_evalFamily (φ : ι → (M →ₗ[K] K)) :
    (evalFamily φ).ker = ⨅ i, (φ i).ker := by
  ext m
  rw [LinearMap.mem_ker, Submodule.mem_iInf]
  constructor
  · intro h i
    rw [LinearMap.mem_ker]
    rw [← evalFamily_apply, h, Pi.zero_apply]
  · intro h
    funext i
    exact h i

variable [FiniteDimensional K M]

/-- **Dimension matrix.** The dimension of the common kernel of a family of
functionals plus the rank of the family (dimension of the range of the evaluation
map, i.e. the rank of the matrix of functionals) equals `dim M`. -/
theorem finrank_commonKernel_add_finrank_range (φ : ι → (M →ₗ[K] K)) :
    finrank K ↥(⨅ i, (φ i).ker) + finrank K (LinearMap.range (evalFamily φ))
      = finrank K M := by
  rw [← ker_evalFamily φ]
  have h := LinearMap.finrank_range_add_finrank_ker (evalFamily φ)
  omega

/-- Only the rank of the family can be subtracted; the number of functionals is
irrelevant unless it equals the rank. -/
theorem finrank_commonKernel_eq_sub (φ : ι → (M →ₗ[K] K)) :
    finrank K ↥(⨅ i, (φ i).ker) =
      finrank K M - finrank K (LinearMap.range (evalFamily φ)) := by
  have h := finrank_commonKernel_add_finrank_range φ
  omega

/-- **Obligation form.** To cut a finite-dimensional space down to dimension at most
`k` by linear conditions, one must certify that the family of conditions has rank at
least `dim M - k`. This is the form in which a local-condition route must deliver its
count: a rank, never a number of places. -/
theorem rank_ge_of_commonKernel_le (φ : ι → (M →ₗ[K] K)) {k : ℕ}
    (h : finrank K ↥(⨅ i, (φ i).ker) ≤ k) :
    finrank K M - k ≤ finrank K (LinearMap.range (evalFamily φ)) := by
  have h2 := finrank_commonKernel_add_finrank_range φ
  omega

/-- **Image preservation.** Conditions that vanish on a subspace `W` cannot shrink it:
any additional local conditions may only cut the part of `M` on which they are nonzero.
This is the formal shape of "the image of the Kummer map is preserved". -/
theorem finrank_le_commonKernel (φ : ι → (M →ₗ[K] K)) (W : Submodule K M)
    (hW : ∀ i, W ≤ (φ i).ker) :
    finrank K ↥W ≤ finrank K ↥(⨅ i, (φ i).ker) := by
  apply Submodule.finrank_mono
  intro w hw
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact fun i => LinearMap.mem_ker.mp (hW i hw)

end DimMatrix

/-! ## 2. Block-sum conditions: one condition per block, one parity per place -/

section BlockSum

variable {Ω κ : Type*} [DecidableEq Ω] [DecidableEq κ]

/-- The functional "sum of the place parities above the `i`-th prime". -/
noncomputable def blockFn (π : Ω → κ) [Fintype Ω] (i : κ) :
    (Ω → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ j ∈ Finset.univ.filter (fun j => π j = i), x j
  map_add' x y := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]

/-- The block-sum map, one coordinate per prime. -/
noncomputable def blockSum (π : Ω → κ) [Fintype Ω] :
    (Ω → ZMod 2) →ₗ[ZMod 2] (κ → ZMod 2) :=
  LinearMap.pi (blockFn π)

lemma blockSum_apply (π : Ω → κ) [Fintype Ω] (x : Ω → ZMod 2) (i : κ) :
    blockSum π x i = ∑ j ∈ Finset.univ.filter (fun j => π j = i), x j :=
  LinearMap.pi_apply (blockFn π) x i

/-- The two descriptions of the same family agree. -/
theorem evalFamily_blockFn (π : Ω → κ) [Fintype Ω] :
    evalFamily (blockFn π) = blockSum π := rfl

variable [Fintype Ω] [Fintype κ]

/-- Sum of a delta function over a finite set. -/
lemma sum_delta (s : Finset Ω) (a : Ω) (c : ZMod 2) :
    ∑ j ∈ s, (if j = a then c else 0) = if a ∈ s then c else 0 := by
  classical
  simp

/-- If every block is nonempty, the block sums are surjective: the local matrix has
full row rank `#κ`. -/
theorem blockSum_surjective (π : Ω → κ) (σ : κ → Ω) (hσ : ∀ i, π (σ i) = i) :
    Function.Surjective (blockSum π) := by
  intro y
  refine ⟨fun j => if j = σ (π j) then y (π j) else 0, ?_⟩
  funext i
  rw [blockSum_apply]
  have hterm : ∀ j ∈ Finset.univ.filter (fun j => π j = i),
      (if j = σ (π j) then y (π j) else 0) = (if j = σ i then y i else 0) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [hj.2]
  rw [Finset.sum_congr rfl hterm, sum_delta]
  rw [if_pos]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ i⟩

/-- The common kernel of the block-sum family has dimension `#Ω - #κ` when the
blocks are nonempty: the number of surviving place parities. -/
theorem finrank_ker_blockSum (π : Ω → κ) (σ : κ → Ω) (hσ : ∀ i, π (σ i) = i) :
    finrank (ZMod 2) (LinearMap.ker (blockSum π)) =
      Fintype.card Ω - Fintype.card κ := by
  have hsurj : Function.Surjective (blockSum π) := blockSum_surjective π σ hσ
  have hrange : LinearMap.range (blockSum π) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim : finrank (ZMod 2) (Ω → ZMod 2) = Fintype.card Ω := by simp
  have hcod : finrank (ZMod 2) (κ → ZMod 2) = Fintype.card κ := by simp
  have h := LinearMap.finrank_range_add_finrank_ker (blockSum π)
  rw [hrange, finrank_top, hdim, hcod] at h
  omega

/-- The rank of the local matrix, i.e. the number of independent conditions. -/
theorem finrank_range_blockSum (π : Ω → κ) (σ : κ → Ω) (hσ : ∀ i, π (σ i) = i) :
    finrank (ZMod 2) (LinearMap.range (blockSum π)) = Fintype.card κ := by
  have hsurj : Function.Surjective (blockSum π) := blockSum_surjective π σ hσ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  simp

end BlockSum

/-! ## 3. The Elkies28 shape: 26 places over 12 rational primes -/

/-- Twelve bad rational primes; ten have two places above, `3` and `5` have three. -/
def piBlocks : Fin 26 → Fin 12 := fun j =>
  if h : (j : ℕ) < 20 then ⟨(j : ℕ) / 2, by have := j.isLt; omega⟩
  else if _h2 : (j : ℕ) < 23 then ⟨10, by omega⟩ else ⟨11, by omega⟩

/-- A section of `piBlocks`, one distinguished place per prime. -/
def sigBlocks : Fin 12 → Fin 26 := fun i =>
  if h : (i : ℕ) < 10 then ⟨2 * (i : ℕ), by have := i.isLt; omega⟩
  else if _h2 : (i : ℕ) < 11 then ⟨20, by omega⟩ else ⟨23, by omega⟩

theorem sigBlocks_spec (i : Fin 12) : piBlocks (sigBlocks i) = i := by
  revert i
  decide

/-- The block sizes: ten blocks of size two and two blocks of size three. -/
theorem piBlocks_card (i : Fin 12) :
    (Finset.univ.filter (fun j : Fin 26 => piBlocks j = i)).card =
      if (i : ℕ) < 10 then 2 else 3 := by
  revert i
  decide

/-- **Fourteen of the twenty-six place parities survive**, not zero. -/
theorem finrank_ker_piBlocks :
    finrank (ZMod 2) (LinearMap.ker (blockSum piBlocks)) = 14 := by
  rw [finrank_ker_blockSum piBlocks sigBlocks sigBlocks_spec]
  simp

/-- The local matrix of the parity conditions has rank twelve. -/
theorem finrank_range_piBlocks :
    finrank (ZMod 2) (LinearMap.range (blockSum piBlocks)) = 12 := by
  rw [finrank_range_blockSum piBlocks sigBlocks sigBlocks_spec]
  simp

/-- Invalid-sample guard, sharp form: the number of independent conditions (12) is
strictly smaller than the number of places (26). -/
theorem rank_lt_places :
    finrank (ZMod 2) (LinearMap.range (blockSum piBlocks)) < Fintype.card (Fin 26) := by
  rw [finrank_range_piBlocks]
  simp

/-- The naive place-count bound would predict a zero-dimensional kernel; it is
false. -/
theorem ker_ne_zero :
    finrank (ZMod 2) (LinearMap.ker (blockSum piBlocks)) ≠
      Fintype.card (Fin 26) - Fintype.card (Fin 26) := by
  rw [finrank_ker_piBlocks]
  simp

/-- Rank-nullity in the evaluation form: `14 + 12 = 26`. -/
theorem dimension_matrix_piBlocks :
    finrank (ZMod 2) ↥(⨅ i : Fin 12, (blockFn piBlocks i).ker)
        + finrank (ZMod 2) (LinearMap.range (evalFamily (blockFn piBlocks))) = 26 := by
  have hker : finrank (ZMod 2) ↥(⨅ i : Fin 12, (blockFn piBlocks i).ker) =
      finrank (ZMod 2) (LinearMap.ker (blockSum piBlocks)) := by
    rw [← ker_evalFamily, evalFamily_blockFn]
  rw [hker, evalFamily_blockFn, finrank_range_piBlocks, finrank_ker_piBlocks]

#print axioms Elkies28.LocalRank.ker_evalFamily
#print axioms Elkies28.LocalRank.finrank_commonKernel_add_finrank_range
#print axioms Elkies28.LocalRank.finrank_commonKernel_eq_sub
#print axioms Elkies28.LocalRank.finrank_le_commonKernel
#print axioms Elkies28.LocalRank.rank_ge_of_commonKernel_le
#print axioms Elkies28.LocalRank.evalFamily_blockFn
#print axioms Elkies28.LocalRank.blockSum_surjective
#print axioms Elkies28.LocalRank.finrank_ker_blockSum
#print axioms Elkies28.LocalRank.finrank_range_blockSum
#print axioms Elkies28.LocalRank.sigBlocks_spec
#print axioms Elkies28.LocalRank.piBlocks_card
#print axioms Elkies28.LocalRank.finrank_ker_piBlocks
#print axioms Elkies28.LocalRank.finrank_range_piBlocks
#print axioms Elkies28.LocalRank.rank_lt_places
#print axioms Elkies28.LocalRank.ker_ne_zero
#print axioms Elkies28.LocalRank.dimension_matrix_piBlocks

end Elkies28.LocalRank
