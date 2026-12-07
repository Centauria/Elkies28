import K28OrdinaryPresentation
import K28RawPrincipalRelations
import K28RetainedColumns

/-!
# Assembly of literal raw principal relations on the retained family

The matrix stores valuations of the fractional raw element `a+b*alpha`, not of
its fixed `c1`-multiple.  This file identifies the original 92945-coordinate
class sum with the retained 92638-coordinate sum, so a raw principal-exponent
certificate yields the actual `ordinaryPi` relation without further reindexing.
No full relation family, generation, or exactness claim is made here.
-/

open NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawAssembly

noncomputable section

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28RetainedColumns
open Elkies28.K28UniversalPrincipalRelations
open Elkies28.K28RawPrincipalRelations

/-- Zero extension exactly commutes with the original and retained class sums. -/
theorem raw_sum_zeroExtend (x : Fin 92638 → ℤ) :
    ∑ c, zeroExtend x c • rawClass c = ∑ j, x j • ordinaryClass j := by
  classical
  let f : Fin 92945 → Additive (ClassGroup (𝓞 K28Cubic.K)) :=
    fun c => zeroExtend x c • rawClass c
  calc
    ∑ c, zeroExtend x c • rawClass c = ∑ c, f c := rfl
    _ = ∑ c ∈ Finset.univ.filter (fun c => c ∈ Set.range FullData.keep), f c := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro c hc hnot
      have hdrop : c ∉ Set.range FullData.keep := by
        intro hmem
        exact hnot (Finset.mem_filter.mpr ⟨hc, hmem⟩)
      simp [f, zeroExtend_of_notMem x c hdrop]
    _ = ∑ c : {c // c ∈ Set.range FullData.keep}, f c := by
      apply Finset.sum_subtype
      intro c
      simp
    _ = ∑ j, x j • ordinaryClass j := by
      symm
      apply Fintype.sum_equiv retainedOrderIso
      intro j
      simp [f, rawClass, ordinaryClass, ordinaryPrime]

/-- The universal finite-family presentation on original primes, applied to a
zero-extended retained row, is exactly the retained finite presentation. -/
theorem finitePi_rawPrime_zeroExtend (x : Fin 92638 → ℤ) :
    finitePi rawPrime (zeroExtend x) = finitePi ordinaryPrime x := by
  simp only [finitePi_apply]
  simpa [rawClass, ordinaryClass] using raw_sum_zeroExtend x

/-- The accepted principal producer's finite presentation is definitionally the
actual `ordinaryPi` projection sum on the produced prime family. -/
theorem ordinaryPi_eq_finitePi : finitePi ordinaryPrime = ordinaryPi := by
  exact finitePi_eq_proj ordinaryPrime

/-- A complete raw principal valuation vector on the original family yields the
literal retained relation in `ker ordinaryPi`.  This theorem deliberately keeps
the numerical valuation equality visible as its input; it does not assert it. -/
theorem ordinaryPi_of_rawPrincipalExponents_eq_zeroExtend
    (i : Fin 149155) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hrow : rawPrincipalExponents a b hab =
      finiteExponents rawPrime (zeroExtend (FullData.A.row i))) :
    ordinaryPi (FullData.A i) = 0 := by
  rw [← ordinaryPi_eq_finitePi, ← finitePi_rawPrime_zeroExtend]
  exact finitePi_eq_zero_of_principalExponents_eq rawPrime
    (zeroExtend (FullData.A.row i)) (rawUnit a b hab) hrow

/-- Equivalent factorization form: an explicit prime-power factorization of the
actual raw fractional principal ideal gives the same literal retained relation. -/
theorem ordinaryPi_of_raw_factorization_zeroExtend
    (i : Fin 149155) (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hfac : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (rawElement a b) =
      (finiteExponents rawPrime (zeroExtend (FullData.A.row i))).prod
        (fun v n => (v.asIdeal : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ n)) :
    ordinaryPi (FullData.A i) = 0 := by
  apply ordinaryPi_of_rawPrincipalExponents_eq_zeroExtend i a b hab
  exact principalExponents_eq_of_factorization (rawUnit a b hab) _ hfac

#print sig Elkies28.K28RawAssembly.raw_sum_zeroExtend
#print sig Elkies28.K28RawAssembly.finitePi_rawPrime_zeroExtend
#print sig Elkies28.K28RawAssembly.ordinaryPi_of_rawPrincipalExponents_eq_zeroExtend
#print sig Elkies28.K28RawAssembly.ordinaryPi_of_raw_factorization_zeroExtend
#print axioms Elkies28.K28RawAssembly.raw_sum_zeroExtend
#print axioms Elkies28.K28RawAssembly.finitePi_rawPrime_zeroExtend
#print axioms Elkies28.K28RawAssembly.ordinaryPi_of_rawPrincipalExponents_eq_zeroExtend
#print axioms Elkies28.K28RawAssembly.ordinaryPi_of_raw_factorization_zeroExtend

end
end Elkies28.K28RawAssembly
