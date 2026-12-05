import FlatLead

/-! Kernel-checked local rules for exact parity-active columns. The Boolean row check
    reads the signed words in order; it performs no inverse or keep lookup per entry.
    The witness check reads one indexed word, not a second copy of any signed row. -/

namespace FullData.ExactLogic

open Elkies28.PackedCSR

/-- Check strictly increasing columns and admission of every odd field in these words.
    Words after `count` are immaterial to `PackedCSR.decodeWords`. -/
def checkWords (allowed : Nat → Bool) (colBase expBase lo : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | count + 1, code =>
    let base := wordBase colBase expBase
    let e := unpackWord colBase (code % base)
    (decide (lo ≤ e.1) && (!odd e.2 || allowed e.1)) &&
      checkWords allowed colBase expBase (e.1 + 1) count (code / base)

theorem checkWords_sound {allowed : Nat → Bool} {colBase expBase lo count code : Nat}
    (h : checkWords allowed colBase expBase lo count code = true) :
    let es := decodeWords colBase expBase count code
    UniqueCols es ∧ (∀ c ∈ es.map Prod.fst, lo ≤ c) ∧ (∀ c ∈ oddCols es, allowed c = true) := by
  induction count generalizing lo code with
  | zero => simp [decodeWords, UniqueCols, oddCols]
  | succ count ih =>
    let base := wordBase colBase expBase
    let e := unpackWord colBase (code % base)
    let es := decodeWords colBase expBase count (code / base)
    change ((decide (lo ≤ e.1) && (!odd e.2 || allowed e.1)) &&
      checkWords allowed colBase expBase (e.1 + 1) count (code / base)) = true at h
    change UniqueCols (e :: es) ∧ (∀ c ∈ (e :: es).map Prod.fst, lo ≤ c) ∧
      (∀ c ∈ oddCols (e :: es), allowed c = true)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have ht : UniqueCols es ∧ (∀ c ∈ es.map Prod.fst, e.1 + 1 ≤ c) ∧
        (∀ c ∈ oddCols es, allowed c = true) := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hc => ?_, ht.1⟩, ?_, ?_⟩
    · have hbad := ht.2.1 e.1 hc
      omega
    · intro c hc
      rcases List.mem_cons.mp hc with hc | hc
      · exact hc ▸ h.1.1
      · have hlt := ht.2.1 c hc
        omega
    · intro c hc
      obtain ⟨f, hf, hcol, hfodd⟩ := mem_oddCols_iff.mp hc
      rcases List.mem_cons.mp hf with rfl | hf
      · simpa only [hfodd, Bool.not_true, Bool.false_or, hcol] using h.1.2
      · exact ht.2.2 c (mem_oddCols_iff.mpr ⟨f, hf, hcol, hfodd⟩)

/-- Direct access to the zero-based word, without building the preceding list. -/
def wordAt (colBase expBase code pos : Nat) : Entry :=
  let base := wordBase colBase expBase
  unpackWord colBase ((code / base ^ pos) % base)

private theorem wordAt_mem (colBase expBase : Nat) {code count pos : Nat}
    (h : pos < count) : wordAt colBase expBase code pos ∈ decodeWords colBase expBase count code := by
  induction pos generalizing code count with
  | zero =>
    cases count with
    | zero => omega
    | succ count => simp [wordAt, decodeWords]
  | succ pos ih =>
    cases count with
    | zero => omega
    | succ count =>
      let base := wordBase colBase expBase
      have ht := ih (code := code / base) (count := count) (by omega)
      unfold wordAt at ht ⊢
      change unpackWord colBase ((code / base / base ^ pos) % base) ∈ _ at ht
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at ht
      exact List.mem_cons_of_mem _ ht

/-- The indexed word is within the decoded row, has the target column, and is odd. -/
def checkHit (colBase expBase code pos col : Nat) : Bool :=
  let e := wordAt colBase expBase (code / colBase) pos
  (decide (pos < code % colBase) && decide (e.1 = col)) && odd e.2

theorem checkHit_sound {colBase expBase code pos col : Nat}
    (h : checkHit colBase expBase code pos col = true) :
    col ∈ oddCols (decode colBase expBase code) := by
  simp only [checkHit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact mem_oddCols_iff.mpr ⟨_, wordAt_mem _ _ h.1.1, h.1.2, h.2⟩

/-- Any admitted column with a checked round trip through `inv` suffices for `covers`. -/
theorem covers_of_allowed {n w : Nat} {keep : Fin n → Fin w} {inv : Nat → Nat}
    {es : List Entry} {allowed : Nat → Bool}
    (hrow : ∀ c ∈ oddCols es, allowed c = true)
    (hcol : ∀ c, allowed c = true → ∃ h : inv c < n, (keep ⟨inv c, h⟩).val = c) :
    covers keep inv es = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨hb, he⟩ := hcol c (hrow c hc)
  rw [dif_pos hb]
  exact decide_eq_true he

end FullData.ExactLogic

#print axioms FullData.ExactLogic.checkWords_sound
#print axioms FullData.ExactLogic.checkHit_sound
#print axioms FullData.ExactLogic.covers_of_allowed
