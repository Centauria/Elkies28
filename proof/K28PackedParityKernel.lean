import DirectFinalProof
import K28Audit.AxiomCheck

/-!
# Packed parity certificate for a right kernel

Each raw column carries one Nat with twenty candidate bits. The row checker walks
exactly the words read by the signed CSR decoder. It verifies strict column order
and bounds and XORs the masks of odd entries, all in a single pass. The separate
support check binds the nonzero masks to the actual kept columns without looking
up the projection on every row occurrence.
-/

namespace Elkies28.K28PackedParityKernel

open scoped BigOperators Matrix
open PackedCSR

private def bitValue (value bit : Nat) : ZMod 2 :=
  if value.testBit bit then 1 else 0

private theorem bitValue_xor (a b bit : Nat) :
    bitValue (a ^^^ b) bit = bitValue a bit + bitValue b bit := by
  simp only [bitValue, Nat.testBit_xor]
  cases a.testBit bit <;> cases b.testBit bit <;> decide

abbrev Amod : Matrix (Fin 149155) (Fin 92638) (ZMod 2) :=
  FullData.A.map (Int.castRingHom (ZMod 2))

/-- Interpret the twenty bits of each raw mask on the actual kept columns. -/
def Nmod (mask : Nat → Nat) : Matrix (Fin 92638) (Fin 20) (ZMod 2) :=
  fun j t => bitValue (mask (FullData.keep j).val) t.val

/-- For parity and first-match lookup, the relevant validity checks are that
columns are in range and distinct. Ignored trailing words are immaterial. -/
private def checkWords (mask : Nat → Nat) (lo acc : Nat) : Nat → Nat → Bool
  | 0, _ => decide (acc = 0)
  | count + 1, code =>
    let base := wordBase 131072 32
    let e := unpackWord 131072 (code % base)
    decide (lo ≤ e.1 ∧ e.1 < 92945) &&
      checkWords mask (e.1 + 1) (if odd e.2 then acc ^^^ mask e.1 else acc) count (code / base)

/-- Check one row of the actual signed CSR against all twenty candidates. -/
def rowCheckWith (rowCode : Nat → Nat) (mask : Nat → Nat) (i : Nat) : Bool :=
  let code := rowCode i
  checkWords mask 0 0 (code % 131072) (code / 131072)

abbrev rowCheck := rowCheckWith FullData.rowCode

/-- Every nonzero raw mask must round-trip through the checked projection. -/
def supportCheckWith (invCode keepCode : Nat → Nat) (mask : Nat → Nat) (c : Nat) : Bool :=
  if mask c = 0 then true else
    decide (invCode c < 92638 ∧ keepCode (invCode c) = c)

abbrev supportCheck := supportCheckWith FullData.invCode FullData.keepCode

private theorem checkWords_sound {mask : Nat → Nat} {lo acc count code : Nat}
    (h : checkWords mask lo acc count code = true) :
    let es := decodeWords 131072 32 count code
    UniqueCols es ∧ (∀ c ∈ es.map Prod.fst, lo ≤ c ∧ c < 92945) ∧
      ∀ t, bitValue acc t + ((oddCols es).map (fun c => bitValue (mask c) t)).sum = 0 := by
  induction count generalizing lo acc code with
  | zero =>
    have ha : acc = 0 := of_decide_eq_true h
    simp [decodeWords, oddCols, UniqueCols, bitValue, ha]
  | succ count ih =>
    let base := wordBase 131072 32
    let e := unpackWord 131072 (code % base)
    let es := decodeWords 131072 32 count (code / base)
    let acc' := if odd e.2 then acc ^^^ mask e.1 else acc
    change (decide (lo ≤ e.1 ∧ e.1 < 92945) &&
      checkWords mask (e.1 + 1) acc' count (code / base)) = true at h
    have hh := Bool.and_eq_true_iff.mp h
    have hc : lo ≤ e.1 ∧ e.1 < 92945 := of_decide_eq_true hh.1
    have ht := ih hh.2
    change UniqueCols (e :: es) ∧ (∀ c ∈ (e :: es).map Prod.fst, lo ≤ c ∧ c < 92945) ∧
      ∀ t, bitValue acc t + ((oddCols (e :: es)).map (fun c => bitValue (mask c) t)).sum = 0
    refine ⟨List.nodup_cons.mpr ⟨fun he => ?_, ht.1⟩, ?_, ?_⟩
    · have hlt := (ht.2.1 e.1 he).1
      omega
    · intro c hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hc
      · have htail := ht.2.1 c hm
        exact ⟨by omega, htail.2⟩
    · intro t
      have heq := ht.2.2 t
      by_cases hodd : odd e.2 = true
      · simpa [acc', oddCols, hodd, bitValue_xor, ← add_assoc] using heq
      · simpa [acc', oddCols, hodd] using heq

private theorem rowCheck_sound {mask : Nat → Nat} {i : Nat}
    (h : rowCheck mask i = true) :
    let es := decode 131072 32 (FullData.rowCode i)
    UniqueCols es ∧ (∀ c ∈ es.map Prod.fst, c < 92945) ∧
      ∀ t, ((oddCols es).map (fun c => bitValue (mask c) t)).sum = 0 := by
  have hl := checkWords_sound (show checkWords mask 0 0 ((FullData.rowCode i) % 131072)
    ((FullData.rowCode i) / 131072) = true from h)
  exact ⟨hl.1, fun c hc => (hl.2.1 c hc).2, fun t => by simpa [decode, bitValue] using hl.2.2 t⟩

private theorem odd_sum_eq_raw_sum {w : Nat} {es : List Entry} (hu : UniqueCols es)
    (hb : ∀ c ∈ es.map Prod.fst, c < w) (u : Nat → ZMod 2) :
    ((oddCols es).map u).sum =
      ∑ j : Fin w, Int.castRingHom (ZMod 2) (lookup es j.val) * u j.val := by
  let cols := oddCols es
  let f : Nat → ZMod 2 := fun c => Int.castRingHom (ZMod 2) (lookup es c) * u c
  have hsub : cols.toFinset ⊆ Finset.range w := by
    intro c hc
    obtain ⟨e, he, hcol, _⟩ := mem_oddCols_iff.mp (List.mem_toFinset.mp hc)
    exact Finset.mem_range.mpr (hb c (List.mem_map.mpr ⟨e, he, hcol⟩))
  change (cols.map u).sum = ∑ j : Fin w, f j.val
  calc
    (cols.map u).sum = cols.toFinset.sum u := (List.sum_toFinset u (oddCols_nodup hu)).symm
    _ = cols.toFinset.sum f := by
      apply Finset.sum_congr rfl
      intro c hc
      change u c = Int.castRingHom (ZMod 2) (lookup es c) * u c
      rw [cast_lookup hu c]
      simp [show c ∈ oddCols es from List.mem_toFinset.mp hc]
    _ = (Finset.range w).sum f := by
      apply Finset.sum_subset hsub
      intro c _ hc
      have hn : c ∉ oddCols es := fun hm => hc (List.mem_toFinset.mpr hm)
      change Int.castRingHom (ZMod 2) (lookup es c) * u c = 0
      rw [cast_lookup hu c]
      simp [hn]
    _ = ∑ j : Fin w, f j.val := (Fin.sum_univ_eq_sum_range f w).symm

private theorem sum_keep_eq_raw (f : Fin 92945 → ZMod 2)
    (hout : ∀ c, c ∉ Set.range FullData.keep → f c = 0) :
    (∑ j : Fin 92638, f (FullData.keep j)) = ∑ c : Fin 92945, f c := by
  classical
  rw [← Finset.sum_image FullData.keep_injective.injOn]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro c _ hc
  apply hout c
  rintro ⟨j, rfl⟩
  exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- The arithmetic check only needs that the raw candidate masks vanish on
columns discarded by the projection. This version accepts a proof of that fact. -/
theorem Amod_mul_Nmod_eq_zero_of_support (mask : Nat → Nat)
    (hrows : FlatLead.scan (rowCheck mask) 0 149155 = true)
    (hsupp : ∀ c : Fin 92945, c ∉ Set.range FullData.keep → mask c.val = 0) :
    Amod * Nmod mask = 0 := by
  apply Matrix.ext
  intro i t
  let es := decode 131072 32 (FullData.rowCode i.val)
  let u : Nat → ZMod 2 := fun c => bitValue (mask c) t.val
  let f : Fin 92945 → ZMod 2 := fun c => Int.castRingHom (ZMod 2) (lookup es c.val) * u c.val
  have hrow := rowCheck_sound (FlatLead.scan_fin hrows i)
  rw [Matrix.mul_apply, Matrix.zero_apply]
  change (∑ j : Fin 92638, f (FullData.keep j)) = 0
  rw [sum_keep_eq_raw f (fun c hc => by simp [f, u, hsupp c hc, bitValue])]
  exact (odd_sum_eq_raw_sum hrow.1 hrow.2.1 u).symm.trans (hrow.2.2 t.val)

/-- Checked sparse row actions and raw-column support imply annihilation by
the actual retained signed matrix modulo two. -/
theorem Amod_mul_Nmod_eq_zero (mask : Nat → Nat)
    (hrows : FlatLead.scan (rowCheck mask) 0 149155 = true)
    (hsupp : FlatLead.scan (supportCheck mask) 0 92945 = true) : Amod * Nmod mask = 0 := by
  apply Amod_mul_Nmod_eq_zero_of_support mask hrows
  intro c hc
  by_contra h
  have hr := FlatLead.scan_fin hsupp c
  have hp : FullData.invCode c.val < 92638 ∧ FullData.keepCode (FullData.invCode c.val) = c.val := by
    simpa [supportCheckWith, h] using hr
  exact hc ⟨⟨FullData.invCode c.val, hp.1⟩, Fin.ext hp.2⟩

private theorem eval_of_minor (mask : Nat → Nat) (free : Fin 20 → Fin 92638)
    (hminor : (Nmod mask).submatrix free id = 1) (v : Fin 20 → ZMod 2) (t : Fin 20) :
    (Nmod mask).mulVecLin v (free t) = v t := by
  change (((Nmod mask).submatrix free id) *ᵥ v) t = v t
  rw [hminor, Matrix.one_mulVec]

private theorem candidate_range_finrank (mask : Nat → Nat) (free : Fin 20 → Fin 92638)
    (hminor : (Nmod mask).submatrix free id = 1) :
    Module.finrank (ZMod 2) (Nmod mask).mulVecLin.range = 20 := by
  have hi : Function.Injective (Nmod mask).mulVecLin := by
    intro v w h
    funext t
    simpa only [eval_of_minor mask free hminor] using congrFun h (free t)
  rw [LinearMap.finrank_range_of_inj hi, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem range_le_ker_of_mul_eq_zero {R C T : Type*} [Fintype C] [Fintype T]
    (B : Matrix R C (ZMod 2)) (D : Matrix C T (ZMod 2)) (h : B * D = 0) :
    D.mulVecLin.range ≤ B.mulVecLin.ker := by
  rintro _ ⟨v, rfl⟩
  change B *ᵥ (D *ᵥ v) = 0
  rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

/-- The certified columns with an identity minor span the entire actual right kernel. -/
theorem ker_eq_range_of_certificate (mask : Nat → Nat) (free : Fin 20 → Fin 92638)
    (h : Amod * Nmod mask = 0) (hminor : (Nmod mask).submatrix free id = 1) :
    Amod.mulVecLin.ker = (Nmod mask).mulVecLin.range := by
  have hle := range_le_ker_of_mul_eq_zero Amod (Nmod mask) h
  have hdim := LinearMap.finrank_range_add_finrank_ker Amod.mulVecLin
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hr : 92618 ≤ Amod.rank := FinalProof.rank_ge_92618
  symm
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [candidate_range_finrank mask free hminor]
  omega

/-- The parity certificate supplies the matching rank upper bound. -/
theorem rank_eq_92618_of_certificate (mask : Nat → Nat) (free : Fin 20 → Fin 92638)
    (h : Amod * Nmod mask = 0) (hminor : (Nmod mask).submatrix free id = 1) :
    Amod.rank = 92618 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker Amod.mulVecLin
  rw [← Matrix.rank, ker_eq_range_of_certificate mask free h hminor,
    candidate_range_finrank mask free hminor, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hdim
  omega

end Elkies28.K28PackedParityKernel

assert_axioms_only Elkies28.K28PackedParityKernel.Amod_mul_Nmod_eq_zero
  Elkies28.K28PackedParityKernel.ker_eq_range_of_certificate
  Elkies28.K28PackedParityKernel.rank_eq_92618_of_certificate
