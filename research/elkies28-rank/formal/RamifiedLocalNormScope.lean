/-
Kernel-checked integer arithmetic behind the scoped local-norm no-go.

This file proves only the factorisation of `K28Cubic.Dfield`, primality of its
listed factors, and completeness of that list for prime divisors. It does not
prove that `Dfield` is the Lean `NumberField.discr`, nor any prime decomposition;
those remain explicitly external GP inputs in the accompanying report.
-/
import K28Cubic
import PrattCertificates

namespace Elkies28.RamifiedLocalNormScope

/-- The small one of the three large field-discriminant factors. -/
def big0 : ℕ := 20650099

/-- Prime factors of the certified field-discriminant integer, with multiplicity. -/
def discFactors : List ℕ :=
  [2, 2, 2, 17, 19, 48463, big0, ElkiesBK.P1, ElkiesBK.P2]

theorem prime_big0 : big0.Prime := by
  norm_num [big0]

theorem discFactors_prime : ∀ q ∈ discFactors, q.Prime := by
  intro q hq
  simp only [discFactors, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Elkies28.Pratt.prime_P1
    | exact Elkies28.Pratt.prime_P2
    | exact prime_big0
    | norm_num

/-- Exact integer factorisation; this is arithmetic on the externally named
integer `Dfield`, not a Lean proof of its identification with `discr K`. -/
theorem Dfield_eq_discFactors_prod :
    K28Cubic.Dfield = ((discFactors.prod : ℕ) : ℤ) := by
  norm_num [K28Cubic.Dfield, discFactors, big0, ElkiesBK.P1, ElkiesBK.P2]

/-- Every prime divisor of the named field-discriminant integer occurs in the
displayed list (and is therefore one of its seven distinct entries). -/
theorem mem_discFactors_of_prime_dvd {q : ℕ} (hq : q.Prime)
    (h : q ∣ K28Cubic.Dfield.natAbs) : q ∈ discFactors := by
  apply Elkies28.Pratt.mem_of_prime_dvd_prod hq discFactors discFactors_prime
  have heq : K28Cubic.Dfield.natAbs = discFactors.prod := by
    rw [Dfield_eq_discFactors_prod]
    norm_num [discFactors, big0, ElkiesBK.P1, ElkiesBK.P2]
  rw [← heq]
  exact h

/-- In characteristic two, the one relation `x+y+z=0` turns three individual
nonvanishing certificates into an exact two-dimensional span. No pairwise
independence or non-equality checks are needed beyond the three nonvanishings. -/
theorem finrank_span_triple_eq_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y z : V} (h : x + y + z = 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({x, y, z} : Set V)) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![x, y] := by
    rw [linearIndependent_fin2]
    constructor
    · simpa using hy
    · intro a ha
      fin_cases a
      · have ha0 : (0 : ZMod 2) • y = x := ha
        rw [zero_smul] at ha0
        exact hx ha0.symm
      · have ha1 : (1 : ZMod 2) • y = x := ha
        rw [one_smul] at ha1
        have hxy : x = y := ha1.symm
        have hz0 : z = 0 := by
          rw [← hxy, ZModModule.add_self, zero_add] at h
          exact h
        exact hz hz0
  have hxyz : z = x + y := by
    calc
      z = -(x + y) := by
        apply eq_neg_of_add_eq_zero_left
        calc
          z + (x + y) = x + y + z := by ac_rfl
          _ = 0 := h
      _ = x + y := ZModModule.neg_eq_self _
  have hspan : Submodule.span (ZMod 2) ({x, y, z} : Set V) =
      Submodule.span (ZMod 2) (Set.range ![x, y]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · rw [hxyz]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)
    · apply Submodule.span_mono
      rintro w ⟨i, rfl⟩
      fin_cases i <;> simp
  rw [hspan]
  simpa using finrank_span_eq_card hli

#print axioms Elkies28.RamifiedLocalNormScope.finrank_span_triple_eq_two
#print axioms Elkies28.RamifiedLocalNormScope.prime_big0
#print axioms Elkies28.RamifiedLocalNormScope.discFactors_prime
#print axioms Elkies28.RamifiedLocalNormScope.Dfield_eq_discFactors_prod
#print axioms Elkies28.RamifiedLocalNormScope.mem_discFactors_of_prime_dvd

end Elkies28.RamifiedLocalNormScope
