import QuotientCircuit

/-! A direct circuit avoids re-evaluating a large pivot solve during kernel
checking. The supplied packets are not trusted: the checker still proves each
sparse row action over the original matrix. -/

namespace Elkies28.QuotientCircuit

/-- A single packet function in original-column coordinates. Only pivot
packets require new data; the free packets and the zeros on the dropped
columns are determined by their class. -/
def classPacket (p d : Nat) (key y x : Nat → Nat) (j : Nat) : Nat :=
  let k := key j
  if k < p then y k else if k < p + d then x (k - p) else 0

theorem classPacket_free {p d j c : Nat} (key y x : Nat → Nat)
    (hkey : key j = p + c) (hc : c < d) :
    classPacket p d key y x j = x c := by
  have h₁ : ¬ p + c < p := by omega
  have h₂ : p + c < p + d := by omega
  simp [classPacket, hkey, h₁, h₂]

theorem classPacket_drop {p d j : Nat} (key y x : Nat → Nat)
    (hkey : p + d ≤ key j) : classPacket p d key y x j = 0 := by
  have h₁ : ¬ key j < p := by omega
  have h₂ : ¬ key j < p + d := by omega
  simp [classPacket, h₁, h₂]

/-- The exact direct packet checks, triangular pivot conditions and the
reversed Padé witness imply rank in the original coordinates. There is no
hypothesis about the provenance of the state packets or about matrix rank. -/
theorem rank_ge_of_circuit_bits_key
    {m n p d q N : Nat} (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (ρ : Fin p → Fin m) (π : Fin p → Fin n) (σ : Fin d → Fin m)
    (free : Fin d → Fin n) (drops : Fin q → Fin n) (key : Fin n → Nat)
    (state x : Nat → Nat) (pivotRows residualRows : Nat → List Nat)
    (cols : List Nat) (r pcode ub vb : Nat)
    (hkey : Function.Injective key) (hinj : Function.Injective π)
    (hzero : ∀ (i : Fin p) (j : Fin n), key j < key (π i) → M (ρ i) j = 0)
    (hnz : ∀ i, M (ρ i) (π i) ≠ 0)
    (hcover : ∀ j, (∃ c, free c = j) ∨ (∃ c, drops c = j) ∨ (∃ i, π i = j))
    (hprow : ∀ (i : Fin p), M.row (ρ i) = sparseRow n (pivotRows i.val))
    (hrrow : ∀ (c : Fin d), M.row (σ c) = sparseRow n (residualRows c.val))
    (hpvalid : ∀ (i : Fin p) (c : Nat), c ∈ pivotRows i.val → c < n)
    (hrvalid : ∀ (c : Fin d) (j : Nat), j ∈ residualRows c.val → j < n)
    (hfreeLookup : ∀ c, state (free c).val = x c.val)
    (hdropLookup : ∀ c, state (drops c).val = 0)
    (hvalid : ∀ c ∈ cols, c < d)
    (hN : N = 2 * d - 1) (hsizeR : Nat.size r = d + 1)
    (hsizeP : Nat.size pcode ≤ d)
    (hpade : (KrylovCert.clMul r (shiftedObservationCodeMod N x cols) ^^^ pcode) % 2 ^ N = 0)
    (hbezout : KrylovCert.clMul r ub ^^^ KrylovCert.clMul pcode vb = 1)
    (hcheck : circuitOK p d state x pivotRows residualRows = true) :
    p + d ≤ M.rank := by
  have hs := circuitOK_sound_packed M ρ σ state x pivotRows residualRows
    hprow hrrow hpvalid hrvalid hcheck
  have hfree : ∀ k < 2 * d, ∀ c,
      packedVector n state k (free c) = freeVector x k c := by
    intro k _ c
    exact packedVector_free state free x hfreeLookup k c
  have hdrop : ∀ k < 2 * d, ∀ c, packedVector n state k (drops c) = 0 := by
    intro k _ c
    simp [packedVector, hdropLookup c]
  have hli : LinearIndependent (ZMod 2) (fun i : Fin d => freeVector x (i.val + 1)) :=
    shifted_linearIndependent_of_bits_z M ρ π σ free drops key
      (packedVector n state) x cols r pcode ub vb hkey hzero hnz hcover
      hs.1 hs.2 hfree hdrop hvalid hN hsizeR hsizeP hpade hbezout
  apply rank_ge_of_triangular_quotient_z_key M ρ π σ key
    (packedVector n state) (freeVector x) hkey hinj hzero hnz
  · intro i k hk
    exact hs.1 i k (by omega)
  · intro k hk
    exact hs.2 k (by omega)
  · exact hli

end Elkies28.QuotientCircuit

#print axioms Elkies28.QuotientCircuit.classPacket_free
#print axioms Elkies28.QuotientCircuit.classPacket_drop
#print axioms Elkies28.QuotientCircuit.rank_ge_of_circuit_bits_key
