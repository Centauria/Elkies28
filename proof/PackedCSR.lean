import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Packed integer CSR rows

`rowCode : Nat → Nat` supplies one literal per row. Choose `colBase` and `expBase`
positive (powers of two recommended). For zero-based column `c` and integer exponent
`x`, write `field = 2 * |x| + (if x < 0 then 1 else 0)` and
`word = c + colBase * field`. Require `c < colBase` and `field < expBase`. At
`wordBase = colBase * expBase`, the first input entry is the least-significant word.
The literal for `k` entries is

    k + colBase * (word₀ + wordBase * (word₁ + wordBase * (...)))

where `k < colBase` and the final tail is zero. Thus the empty row is `0` and the
`colBase` digit at the bottom gives structural recursion fuel. For 92,945 columns,
`colBase = 2^17` fits all columns and all row counts; select `expBase` only after
checking the maximum sign-coded field. Canonical CSR rows use strictly increasing
columns and nonzero exponents. The total decoder uses first-match lookup with zero
for an absent column; optional `rowOK` rejects noncanonical CSR rows.

The matrix uses the decoded **signed integers**, not an independently supplied F₂
payload. The parity bridge admits either an arbitrary `keep` (test original-column
membership), or a sparse projected support obtained with a proposed inverse `inv`
checked only on odd entries. To use `project_sparse_row`, prove `rowOK` and
`covers` per row, and prove `keep` injective (for example, via `inv ∘ Fin.val ∘ keep`
returning each reduced column value). `exact_keep` then characterizes the range of
`keep` given one odd-row witness per retained column; it does not enforce the order
of `keep`. These lemmas do not identify any external file with a set of generated
literals; generation and independent replay are separate steps.
-/

namespace Elkies28.PackedCSR

/-- A zero-based column and a sign-coded exponent field. -/
abbrev Entry := Nat × Nat

/-- An exponent field is twice the magnitude plus a low sign bit. -/
def encodeField : ℤ → Nat
  | .ofNat a => 2 * a
  | .negSucc a => 2 * (a + 1) + 1

def signed (field : Nat) : ℤ :=
  if field % 2 = 0 then (field / 2 : Nat) else -((field / 2 : Nat) : ℤ)

def odd (field : Nat) : Bool := decide (field / 2 % 2 = 1)

@[simp] theorem signed_encodeField (x : ℤ) : signed (encodeField x) = x := by
  cases x with
  | ofNat a =>
    have hm : (2 * a) % 2 = 0 := by omega
    have hd : (2 * a) / 2 = a := by omega
    simp [encodeField, signed, hm, hd]
  | negSucc a =>
    have hm : (2 * (a + 1) + 1) % 2 ≠ 0 := by omega
    have hd : (2 * (a + 1) + 1) / 2 = a + 1 := by omega
    rw [encodeField, signed, ite_eq_right hm, hd]
    rfl

theorem cast_signed (field : Nat) :
    Int.castRingHom (ZMod 2) (signed field) = if odd field then 1 else 0 := by
  have h : (((field / 2 : Nat) : ℤ) : ZMod 2) = if odd field then 1 else 0 := by
    rw [Int.cast_natCast, ← ZMod.natCast_mod (field / 2) 2]
    have hlt := Nat.mod_lt (field / 2) (by decide : 0 < 2)
    have hz : field / 2 % 2 = 0 ∨ field / 2 % 2 = 1 := by omega
    rcases hz with hz | hz <;> simp [odd, hz]
  rw [Int.coe_castRingHom, signed]
  split
  · exact h
  · change ((-((field / 2 : Nat) : ℤ) : ℤ) : ZMod 2) = _
    rw [Int.cast_neg, ZMod.neg_eq_self_mod_two, h]

def wordBase (colBase expBase : Nat) : Nat := colBase * expBase

def packWord (colBase : Nat) (e : Entry) : Nat := e.1 + colBase * e.2

def unpackWord (colBase word : Nat) : Entry := (word % colBase, word / colBase)

/-- Pack words without the low count digit. Generators can instead emit the resulting literal. -/
def packWords (colBase expBase : Nat) : List Entry → Nat
  | [] => 0
  | e :: es => packWord colBase e + wordBase colBase expBase * packWords colBase expBase es

def pack (colBase expBase : Nat) (es : List Entry) : Nat :=
  es.length + colBase * packWords colBase expBase es

/-- Decode exactly `count` words, using structurally decreasing fuel. -/
def decodeWords (colBase expBase : Nat) : Nat → Nat → List Entry
  | 0, _ => []
  | count + 1, code =>
    let base := wordBase colBase expBase
    unpackWord colBase (code % base) :: decodeWords colBase expBase count (code / base)

def decode (colBase expBase code : Nat) : List Entry :=
  decodeWords colBase expBase (code % colBase) (code / colBase)

private theorem packWord_lt {colBase expBase : Nat} {e : Entry}
    (hc : e.1 < colBase) (he : e.2 < expBase) :
    packWord colBase e < wordBase colBase expBase := by
  calc
    e.1 + colBase * e.2 < colBase + colBase * e.2 := Nat.add_lt_add_right hc _
    _ = colBase * (e.2 + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ colBase * expBase := Nat.mul_le_mul_left _ (by omega)

private theorem unpackWord_packWord {colBase : Nat} {e : Entry} (hc : e.1 < colBase) :
    unpackWord colBase (packWord colBase e) = e := by
  have hb : 0 < colBase := by omega
  simp [unpackWord, packWord, Nat.add_mul_div_left _ _ hb,
    Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc]

private theorem decodeWords_packWords (colBase expBase : Nat) (es : List Entry)
    (hfields : ∀ e ∈ es, e.1 < colBase ∧ e.2 < expBase) :
    decodeWords colBase expBase es.length (packWords colBase expBase es) = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := hfields e List.mem_cons_self
    have hword := packWord_lt he.1 he.2
    have hbase : 0 < wordBase colBase expBase := by omega
    simp [packWords, decodeWords, Nat.add_mul_div_left _ _ hbase, Nat.mod_eq_of_lt hword,
      Nat.div_eq_of_lt hword, unpackWord_packWord he.1,
      ih (fun f hf => hfields f (List.mem_cons_of_mem e hf))]

/-- Exact little-endian round trip; the hypotheses prevent digit carry and count wraparound. -/
theorem decode_pack (colBase expBase : Nat) (es : List Entry) (hcount : es.length < colBase)
    (hfields : ∀ e ∈ es, e.1 < colBase ∧ e.2 < expBase) :
    decode colBase expBase (pack colBase expBase es) = es := by
  have hb : 0 < colBase := by omega
  simp [decode, pack, Nat.add_mul_div_left _ _ hb, Nat.mod_eq_of_lt hcount,
    Nat.div_eq_of_lt hcount, decodeWords_packWords _ _ _ hfields]

/-- A column absent from the decoded list has field `0`; otherwise use the first hit. -/
def lookupField (col : Nat) : List Entry → Nat
  | [] => 0
  | e :: es => if col = e.1 then e.2 else lookupField col es

def lookup (es : List Entry) (col : Nat) : ℤ := signed (lookupField col es)

abbrev UniqueCols (es : List Entry) : Prop := (es.map Prod.fst).Nodup

theorem lookup_eq_zero_of_notMem {es : List Entry} {col : Nat}
    (hc : col ∉ es.map Prod.fst) : lookup es col = 0 := by
  unfold lookup
  suffices lookupField col es = 0 by simp [this, signed]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hc
    exact (ite_eq_right hc.1).trans (ih hc.2)

private theorem lookupField_eq_of_mem {es : List Entry} (hu : UniqueCols es) {e : Entry}
    (he : e ∈ es) : lookupField e.1 es = e.2 := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    have ha : a.1 ∉ es.map Prod.fst ∧ UniqueCols es := List.nodup_cons.mp hu
    rcases List.mem_cons.mp he with rfl | he
    · exact ite_eq_left rfl
    · have hne : e.1 ≠ a.1 := fun h => ha.1 (List.mem_map.mpr ⟨e, he, h⟩)
      exact (ite_eq_right hne).trans (ih ha.2 he)

theorem lookup_eq_signed_of_mem {es : List Entry} (hu : UniqueCols es) {e : Entry}
    (he : e ∈ es) : lookup es e.1 = signed e.2 :=
  congrArg signed (lookupField_eq_of_mem hu he)

/-- Parities computed directly from the magnitude, in original column order. -/
def oddCols : List Entry → List Nat
  | [] => []
  | e :: es => if odd e.2 then e.1 :: oddCols es else oddCols es

theorem mem_oddCols_iff {es : List Entry} {col : Nat} :
    col ∈ oddCols es ↔ ∃ e ∈ es, e.1 = col ∧ odd e.2 = true := by
  induction es with
  | nil => simp [oddCols]
  | cons e es ih =>
    have hsplit : (∃ v ∈ e :: es, v.1 = col ∧ odd v.2 = true) ↔
        (e.1 = col ∧ odd e.2 = true) ∨ (∃ v ∈ es, v.1 = col ∧ odd v.2 = true) := by
      constructor
      · rintro ⟨v, hv, hcol, hodd⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact Or.inl ⟨hcol, hodd⟩
        · exact Or.inr ⟨v, hv, hcol, hodd⟩
      · rintro (⟨hcol, hodd⟩ | ⟨v, hv, hcol, hodd⟩)
        · exact ⟨e, List.mem_cons_self, hcol, hodd⟩
        · exact ⟨v, List.mem_cons_of_mem e hv, hcol, hodd⟩
    rw [hsplit, ← ih]
    by_cases h : odd e.2 = true <;> simp [oddCols, h, eq_comm]

theorem oddCols_nodup {es : List Entry} (hu : UniqueCols es) : (oddCols es).Nodup := by
  revert hu
  induction es with
  | nil => intro _; simp [oddCols]
  | cons e es ih =>
    intro hu
    have hu' : UniqueCols es := (List.nodup_cons.mp hu).2
    by_cases ho : odd e.2 = true
    · simp only [oddCols, ho, ↓reduceIte, List.nodup_cons]
      constructor
      · intro hc
        obtain ⟨f, hf, hcol, _⟩ := mem_oddCols_iff.mp hc
        exact (List.nodup_cons.mp hu).1 (List.mem_map.mpr ⟨f, hf, hcol⟩)
      · exact ih hu'
    · simpa [oddCols, ho] using ih hu'

theorem cast_lookup {es : List Entry} (hu : UniqueCols es) (col : Nat) :
    Int.castRingHom (ZMod 2) (lookup es col) = if col ∈ oddCols es then 1 else 0 := by
  by_cases hc : col ∈ es.map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    rw [lookup_eq_signed_of_mem hu he, cast_signed]
    have hm : e.1 ∈ oddCols es ↔ odd e.2 = true := by
      constructor
      · intro h
        obtain ⟨f, hf, hfcol, hfodd⟩ := mem_oddCols_iff.mp h
        have hfields := lookupField_eq_of_mem hu hf
        rw [hfcol, lookupField_eq_of_mem hu he] at hfields
        rwa [hfields]
      · intro h
        exact mem_oddCols_iff.mpr ⟨e, he, rfl, h⟩
    by_cases h : odd e.2 = true
    · simp [h, hm.mpr h]
    · have hn : e.1 ∉ oddCols es := fun hh => h (hm.mp hh)
      simp [h, hn]
  · have hn : col ∉ oddCols es := fun h =>
      let ⟨e, he, hj, _⟩ := mem_oddCols_iff.mp h
      hc (List.mem_map.mpr ⟨e, he, hj⟩)
    simp [lookup_eq_zero_of_notMem hc, hn]

/-- Linear-time strict order check, parameterized by an inclusive lower bound. -/
def orderedFrom (lo : Nat) : List Entry → Bool
  | [] => true
  | e :: es => decide (lo ≤ e.1) && orderedFrom (e.1 + 1) es

private theorem orderedFrom_sound {es : List Entry} {lo : Nat}
    (h : orderedFrom lo es = true) :
    UniqueCols es ∧ ∀ c ∈ es.map Prod.fst, lo ≤ c := by
  induction es generalizing lo with
  | nil => simp [UniqueCols]
  | cons e es ih =>
    have hh : lo ≤ e.1 ∧ orderedFrom (e.1 + 1) es = true := by simpa [orderedFrom] using h
    have ht := ih hh.2
    refine ⟨List.nodup_cons.mpr ⟨fun hc => ?_, ht.1⟩, ?_⟩
    · have := ht.2 _ hc
      omega
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hh.1
      · have := ht.2 _ hc
        omega

/-- Check bounds, nonzero exponents, strict order and absence of trailing packed data. -/
def rowOK (w colBase expBase code : Nat) : Bool :=
  let es := decode colBase expBase code
  decide (0 < colBase ∧ 0 < expBase) &&
  es.all (fun e => decide (e.1 < w ∧ 2 ≤ e.2)) &&
  orderedFrom 0 es && decide (pack colBase expBase es = code)

theorem rowOK_unique {w colBase expBase code : Nat} (h : rowOK w colBase expBase code = true) :
    UniqueCols (decode colBase expBase code) := by
  simp only [rowOK, Bool.and_eq_true] at h
  exact (orderedFrom_sound h.1.2).1

variable {m w n : Nat}

/-- The full integer matrix, with the original column numbering. -/
def raw (colBase expBase : Nat) (rowCode : Nat → Nat) : Matrix (Fin m) (Fin w) ℤ :=
  Matrix.of fun i j => lookup (decode colBase expBase (rowCode i.val)) j.val

/-- The integer matrix restricted along the explicit kept-column map. -/
def project (colBase expBase : Nat) (rowCode : Nat → Nat) (keep : Fin n → Fin w) :
    Matrix (Fin m) (Fin n) ℤ :=
  (raw colBase expBase rowCode).submatrix id keep

@[simp] theorem raw_apply (colBase expBase : Nat) (rowCode : Nat → Nat)
    (i : Fin m) (j : Fin w) :
    raw colBase expBase rowCode i j = lookup (decode colBase expBase (rowCode i.val)) j.val := rfl

@[simp] theorem project_apply (colBase expBase : Nat) (rowCode : Nat → Nat)
    (keep : Fin n → Fin w) (i : Fin m) (j : Fin n) :
    project colBase expBase rowCode keep i j = raw colBase expBase rowCode i (keep j) := rfl

theorem raw_parity_row (colBase expBase : Nat) (rowCode : Nat → Nat) (i : Fin m)
    (hu : UniqueCols (decode colBase expBase (rowCode i.val))) :
    ((raw (w := w) colBase expBase rowCode).map (Int.castRingHom (ZMod 2))).row i =
      fun j => if j.val ∈ oddCols (decode colBase expBase (rowCode i.val)) then 1 else 0 := by
  funext j
  exact cast_lookup hu j.val

/-- Row-wise parity of the integer projection, for any `keep`. -/
theorem project_parity_row (colBase expBase : Nat) (rowCode : Nat → Nat) (keep : Fin n → Fin w)
    (i : Fin m) (hu : UniqueCols (decode colBase expBase (rowCode i.val))) :
    ((project colBase expBase rowCode keep).map (Int.castRingHom (ZMod 2))).row i =
      fun j => if (keep j).val ∈ oddCols (decode colBase expBase (rowCode i.val)) then 1 else 0 := by
  funext j
  exact cast_lookup hu (keep j).val

/-- Every odd original column must be covered; `inv` may use arbitrary defaults elsewhere. -/
def covers (keep : Fin n → Fin w) (inv : Nat → Nat) (es : List Entry) : Bool :=
  (oddCols es).all (fun c => if h : inv c < n then decide ((keep ⟨inv c, h⟩).val = c) else false)

def projectedCols (inv : Nat → Nat) (es : List Entry) : List Nat := (oddCols es).map inv

theorem exists_keep_of_covers {keep : Fin n → Fin w} {inv : Nat → Nat} {es : List Entry}
    (h : covers keep inv es = true) {c : Nat} (hc : c ∈ oddCols es) :
    ∃ j : Fin n, j.val = inv c ∧ (keep j).val = c := by
  have he := List.all_eq_true.mp h c hc
  by_cases hj : inv c < n
  · exact ⟨⟨inv c, hj⟩, rfl, by simpa [hj] using he⟩
  · simp [hj] at he

theorem keep_injective_of_inv_keep {keep : Fin n → Fin w} {inv : Nat → Nat}
    (h : ∀ j : Fin n, inv (keep j).val = j.val) : Function.Injective keep := by
  intro a b hab
  exact Fin.ext ((h a).symm.trans ((congrArg (fun j : Fin w => inv j.val) hab).trans (h b)))

theorem mem_projectedCols_iff {keep : Fin n → Fin w} {inv : Nat → Nat} {es : List Entry}
    (hi : Function.Injective keep) (hc : covers keep inv es = true) (j : Fin n) :
    j.val ∈ projectedCols inv es ↔ (keep j).val ∈ oddCols es := by
  rw [projectedCols, List.mem_map]
  constructor
  · rintro ⟨c, hmem, hval⟩
    obtain ⟨j', hj', hk⟩ := exists_keep_of_covers hc hmem
    have h : j' = j := Fin.ext (hj'.trans hval)
    subst j'
    exact hk.symm ▸ hmem
  · intro hmem
    obtain ⟨j', hj', hk⟩ := exists_keep_of_covers hc hmem
    have h : j' = j := hi (Fin.ext hk)
    subst j'
    exact ⟨(keep j).val, hmem, hj'.symm⟩

theorem nodup_projectedCols {keep : Fin n → Fin w} {inv : Nat → Nat} {es : List Entry}
    (hu : UniqueCols es) (hc : covers keep inv es = true) :
    (projectedCols inv es).Nodup := by
  unfold projectedCols
  apply List.Nodup.map_on (l := oddCols es) (f := inv) ?_ (oddCols_nodup hu)
  intro a ha b hb hab
  obtain ⟨ja, hja, hka⟩ := exists_keep_of_covers hc ha
  obtain ⟨jb, hjb, hkb⟩ := exists_keep_of_covers hc hb
  have hjab : ja = jb := Fin.ext (hja.trans (hab.trans hjb.symm))
  calc
    a = (keep ja).val := hka.symm
    _ = (keep jb).val := by rw [hjab]
    _ = b := hkb

/-- A lead checker can consume just the sparsely decoded, renumbered odd columns. -/
theorem project_sparse_row (colBase expBase : Nat) (rowCode : Nat → Nat) (keep : Fin n → Fin w)
    (inv : Nat → Nat) (i : Fin m) (hi : Function.Injective keep)
    (hu : UniqueCols (decode colBase expBase (rowCode i.val)))
    (hc : covers keep inv (decode colBase expBase (rowCode i.val)) = true) :
    ((project colBase expBase rowCode keep).map (Int.castRingHom (ZMod 2))).row i =
      fun j => if j.val ∈ projectedCols inv (decode colBase expBase (rowCode i.val)) then 1 else 0 := by
  rw [project_parity_row colBase expBase rowCode keep i hu]
  funext j
  have hm := mem_projectedCols_iff hi hc j
  by_cases h : j.val ∈ projectedCols inv (decode colBase expBase (rowCode i.val))
  · simp [h, hm.mp h]
  · have hn : (keep j).val ∉ oddCols (decode colBase expBase (rowCode i.val)) :=
      fun hh => h (hm.mpr hh)
    simp [h, hn]

/-- Coverage plus a witnessed odd entry for every kept column is the exact keep criterion. -/
theorem exact_keep (colBase expBase : Nat) (rowCode : Nat → Nat) (keep : Fin n → Fin w)
    (inv : Nat → Nat) (witness : Fin n → Fin m)
    (hu : ∀ i : Fin m, UniqueCols (decode colBase expBase (rowCode i.val)))
    (hc : ∀ i : Fin m, covers keep inv (decode colBase expBase (rowCode i.val)) = true)
    (hw : ∀ j : Fin n, (keep j).val ∈ oddCols (decode colBase expBase (rowCode (witness j).val)))
    (c : Fin w) :
    c ∈ Set.range keep ↔ ∃ i : Fin m,
      (raw colBase expBase rowCode).map (Int.castRingHom (ZMod 2)) i c ≠ 0 := by
  have hrow (i : Fin m) :
      (raw colBase expBase rowCode).map (Int.castRingHom (ZMod 2)) i c ≠ 0 ↔
      c.val ∈ oddCols (decode colBase expBase (rowCode i.val)) := by
    change ((raw colBase expBase rowCode).map (Int.castRingHom (ZMod 2))).row i c ≠ 0 ↔ _
    rw [raw_parity_row colBase expBase rowCode i (hu i)]
    by_cases h : c.val ∈ oddCols (decode colBase expBase (rowCode i.val)) <;> simp [h]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨witness j, (hrow (witness j)).mpr (hw j)⟩
  · rintro ⟨i, h⟩
    obtain ⟨j, _, hj⟩ := exists_keep_of_covers (hc i) ((hrow i).mp h)
    exact ⟨j, Fin.ext hj⟩

/-- Optional bridge to a bitmask/XOR checker. Use sparse supports instead if masks are costly. -/
def supportMask : List Nat → Nat
  | [] => 0
  | c :: cs => (1 <<< c) ||| supportMask cs

theorem testBit_supportMask (cs : List Nat) (j : Nat) :
    (supportMask cs).testBit j = true ↔ j ∈ cs := by
  induction cs with
  | nil => simp [supportMask]
  | cons c cs ih =>
    simp only [supportMask, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem project_mask_row (colBase expBase : Nat) (rowCode : Nat → Nat) (keep : Fin n → Fin w)
    (inv : Nat → Nat) (i : Fin m) (hi : Function.Injective keep)
    (hu : UniqueCols (decode colBase expBase (rowCode i.val)))
    (hc : covers keep inv (decode colBase expBase (rowCode i.val)) = true) :
    ((project colBase expBase rowCode keep).map (Int.castRingHom (ZMod 2))).row i =
      fun j => if (supportMask (projectedCols inv (decode colBase expBase (rowCode i.val)))).testBit
        j.val then 1 else 0 := by
  rw [project_sparse_row colBase expBase rowCode keep inv i hi hu hc]
  funext j
  simp only [testBit_supportMask]

end Elkies28.PackedCSR

#print axioms Elkies28.PackedCSR.signed_encodeField
#print axioms Elkies28.PackedCSR.decode_pack
#print axioms Elkies28.PackedCSR.lookup_eq_signed_of_mem
#print axioms Elkies28.PackedCSR.lookup_eq_zero_of_notMem
#print axioms Elkies28.PackedCSR.rowOK_unique
#print axioms Elkies28.PackedCSR.raw_parity_row
#print axioms Elkies28.PackedCSR.project_parity_row
#print axioms Elkies28.PackedCSR.keep_injective_of_inv_keep
#print axioms Elkies28.PackedCSR.project_sparse_row
#print axioms Elkies28.PackedCSR.exact_keep
#print axioms Elkies28.PackedCSR.project_mask_row
