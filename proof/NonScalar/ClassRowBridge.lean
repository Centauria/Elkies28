import K28UniversalPrincipalRelations
import K28OrdinaryPresentation
import NonScalar.IdealBridge

/-!
# Literal packed-CSR rows as certified class-relation rows

The row decoder in this file consults one `FullData.rowCode` literal at a time.  It
never invokes a check quantified over all 149155 rows.  A signed retained list is
mapped to original columns with `FullData.keep`; the low bit of each exponent field
is its sign, not a parity substitute for a signed valuation.
-/

open NumberField

namespace Elkies28.NonScalar.ClassRowBridge

set_option maxRecDepth 100000

open Elkies28.PackedCSR
open Elkies28.K28OrdinaryPresentation
open Elkies28.K28UniversalPrincipalRelations
open K28NonScalar

/-- Encode a signed retained sparse row in the original packed-CSR coordinates.
The sign-coded field is `2*k` for `k` and `2*k+1` for `-(k+1)`. -/
def encodeSignedRow (xs : List (Fin 92638 × ℤ)) : List Entry :=
  xs.map fun x => ((FullData.keep x.1).val, encodeField x.2)

/-- Lightweight original-coordinate extension.  This is definitionally the same
`Function.extend FullData.keep x 0` as `K28RetainedColumns.zeroExtend`; keeping
the definition here avoids importing the full-matrix exactness/audit modules. -/
noncomputable def rawZeroExtend (x : Fin 92638 → ℤ) : Fin 92945 → ℤ :=
  Function.extend FullData.keep x 0

@[simp] theorem rawZeroExtend_keep (x : Fin 92638 → ℤ) (j : Fin 92638) :
    rawZeroExtend x (FullData.keep j) = x j :=
  FullData.keep_injective.extend_apply x 0 j

@[simp] theorem rawZeroExtend_of_notMem (x : Fin 92638 → ℤ) (c : Fin 92945)
    (hc : c ∉ Set.range FullData.keep) : rawZeroExtend x c = 0 :=
  Function.extend_apply' (f := FullData.keep) x (fun _ => 0) c hc

/-- Raw-prime equality at an authenticated retained entry.  In particular this
is a per-column fact; it does not manufacture an ordinary root certificate at a
special prime merely from its `Fin` index. -/
theorem rawPrime_of_keep (j : Fin 92638) :
    rawPrime (FullData.keep j) = ordinaryPrime j := rfl

/-- The original class sum of a raw-zero-extended vector is the retained sum.
This is the same elementary reindexing used in `K28RawAssembly`. -/
theorem raw_sum_rawZeroExtend (x : Fin 92638 → ℤ) :
    ∑ c, rawZeroExtend x c • rawClass c = ∑ j, x j • ordinaryClass j := by
  classical
  let f : Fin 92945 → Additive (ClassGroup (𝓞 K28Cubic.K)) :=
    fun c => rawZeroExtend x c • rawClass c
  calc
    ∑ c, rawZeroExtend x c • rawClass c = ∑ c, f c := by simp only [f]
    _ = ∑ c ∈ Finset.univ.filter (fun c => c ∈ Set.range FullData.keep), f c := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hc hnot
      have hdrop : c ∉ Set.range FullData.keep := fun hmem =>
        hnot (Finset.mem_filter.mpr ⟨hc, hmem⟩)
      simp [f, rawZeroExtend_of_notMem x c hdrop]
    _ = ∑ c : {c // c ∈ Set.range FullData.keep}, f c := by
      apply Finset.sum_subtype
      intro c
      simp
    _ = ∑ j, x j • ordinaryClass j := by
      symm
      let e : Fin 92638 ≃ Set.range FullData.keep :=
        Equiv.ofInjective FullData.keep FullData.keep_injective
      apply Fintype.sum_equiv e
      intro j
      simp [f, e, rawClass, ordinaryClass, ordinaryPrime]

@[simp] theorem sparseRow_apply_zero_of_notMem {n : ℕ}
    {xs : List (Fin n × ℤ)} {j : Fin n} (hj : j ∉ xs.map Prod.fst) :
    sparseRow xs j = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hj
    rw [sparseRow_cons, Pi.add_apply, ih hj.2]
    simp [hj.1]

@[simp] theorem sparseRow_apply_of_mem {n : ℕ} {xs : List (Fin n × ℤ)}
    (hu : (xs.map Prod.fst).Nodup) {x : Fin n × ℤ} (hx : x ∈ xs) :
    sparseRow xs x.1 = x.2 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    have hy : y.1 ∉ ys.map Prod.fst ∧ (ys.map Prod.fst).Nodup := List.nodup_cons.mp hu
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [sparseRow_cons, Pi.add_apply, Pi.single_eq_same,
        sparseRow_apply_zero_of_notMem hy.1, add_zero]
    · rw [sparseRow_cons, Pi.add_apply, ih hy.2 hx]
      have hne : y.1 ≠ x.1 := fun h =>
        hy.1 (List.mem_map.mpr ⟨x, hx, h.symm⟩)
      simp [hne]

/-- Keep injectivity makes original-column uniqueness a consequence of retained
coordinate uniqueness, independently of signs or exponent magnitudes. -/
theorem uniqueCols_encodeSignedRow {xs : List (Fin 92638 × ℤ)}
    (hxs : (xs.map Prod.fst).Nodup) : UniqueCols (encodeSignedRow xs) := by
  have hk : Function.Injective (fun j : Fin 92638 => (FullData.keep j).val) :=
    fun _ _ h => FullData.keep_injective (Fin.ext h)
  have hm := hxs.map hk
  simpa only [encodeSignedRow, UniqueCols, List.map_map, Function.comp_def] using hm

/-- Identify the actual signed matrix row with a finite retained exponent list.
Only the indicated packed literal is reduced.  The encoded-list equality also
proves that omitted original coordinates decode to zero. -/
theorem A_row_eq_sparseRow_of_encode_decode
    (i : Fin 149155) (xs : List (Fin 92638 × ℤ))
    (hdecode : decode 131072 32 (FullData.rowCode i.val) = encodeSignedRow xs)
    (hxs : (xs.map Prod.fst).Nodup) :
    FullData.A.row i = sparseRow xs := by
  have hcode : UniqueCols (encodeSignedRow xs) := uniqueCols_encodeSignedRow hxs
  funext j
  change lookup (decode 131072 32 (FullData.rowCode i.val)) (FullData.keep j).val =
    sparseRow xs j
  rw [hdecode]
  by_cases hj : j ∈ xs.map Prod.fst
  · obtain ⟨x, hx, hxj⟩ := List.mem_map.mp hj
    subst j
    rw [sparseRow_apply_of_mem hxs hx]
    have he : ((FullData.keep x.1).val, encodeField x.2) ∈ encodeSignedRow xs :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [lookup_eq_signed_of_mem hcode he, signed_encodeField]
  · rw [sparseRow_apply_zero_of_notMem hj, lookup_eq_zero_of_notMem]
    intro hc
    obtain ⟨e, he, hkeep⟩ := List.mem_map.mp hc
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp he
    rw [← hxe] at hkeep
    have hxj : x.1 = j := FullData.keep_injective (Fin.ext hkeep)
    exact hj (List.mem_map.mpr ⟨x, hx, hxj⟩)

/-- Function-valued form for consumers using `FullData.A i` rather than `.row i`. -/
theorem A_eq_sparseRow_of_encode_decode
    (i : Fin 149155) (xs : List (Fin 92638 × ℤ))
    (hdecode : decode 131072 32 (FullData.rowCode i.val) = encodeSignedRow xs)
    (hxs : (xs.map Prod.fst).Nodup) :
    FullData.A i = sparseRow xs :=
  A_row_eq_sparseRow_of_encode_decode i xs hdecode hxs

/-- The retained finite presentation is exactly the ordinary projection. -/
theorem ordinaryPi_eq_finitePi : finitePi ordinaryPrime = ordinaryPi :=
  finitePi_eq_proj ordinaryPrime

/-- Original-family finite presentation commutes with lightweight raw zero extension. -/
theorem finitePi_rawPrime_rawZeroExtend (x : Fin 92638 → ℤ) :
    finitePi rawPrime (rawZeroExtend x) = finitePi ordinaryPrime x := by
  simp only [finitePi_apply]
  simpa [rawClass, ordinaryClass] using raw_sum_rawZeroExtend x

/-- Once all principal valuations, including zero outside the raw family, have
been certified, a literal packed row is a genuine ordinary class relation.  The
generic unit parameter accepts `rawUnit a b hab` by specialization, without
importing the much heavier raw assembly/audit development.  This theorem makes
no valuation certificate itself. -/
theorem ordinaryPi_A_eq_zero_of_principalExponents
    (i : Fin 149155) (γ : K28Cubic.Kˣ)
    (xs : List (Fin 92638 × ℤ))
    (hA : FullData.A i = sparseRow xs)
    (hval : principalExponents γ =
      finiteExponents rawPrime (rawZeroExtend (sparseRow xs))) :
    ordinaryPi (FullData.A i) = 0 := by
  rw [hA]
  rw [← ordinaryPi_eq_finitePi, ← finitePi_rawPrime_rawZeroExtend]
  exact finitePi_eq_zero_of_principalExponents_eq rawPrime
    (rawZeroExtend (sparseRow xs)) γ hval


/-- Row-valued endpoint with the same explicit principal-valuation premise.
Rewriting with `hA` avoids elaborating an equality between differently displayed
matrix-row/function forms of a concrete, fully populated matrix. -/
theorem ordinaryPi_A_row_eq_zero_of_principalExponents
    (i : Fin 149155) (γ : K28Cubic.Kˣ)
    (xs : List (Fin 92638 × ℤ))
    (hA : FullData.A.row i = sparseRow xs)
    (hval : principalExponents γ =
      finiteExponents rawPrime (rawZeroExtend (sparseRow xs))) :
    ordinaryPi (FullData.A.row i) = 0 := by
  rw [hA]
  rw [← ordinaryPi_eq_finitePi, ← finitePi_rawPrime_rawZeroExtend]
  exact finitePi_eq_zero_of_principalExponents_eq rawPrime
    (rawZeroExtend (sparseRow xs)) γ hval

#print axioms Elkies28.NonScalar.ClassRowBridge.A_row_eq_sparseRow_of_encode_decode
#print axioms Elkies28.NonScalar.ClassRowBridge.ordinaryPi_A_eq_zero_of_principalExponents
#print axioms Elkies28.NonScalar.ClassRowBridge.ordinaryPi_A_row_eq_zero_of_principalExponents

end Elkies28.NonScalar.ClassRowBridge
