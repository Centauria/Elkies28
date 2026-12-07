import K28SparseMain
import K28LargeRamifiedDecompositions

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open Elkies28.PackedCSR

namespace Elkies28.K28SpecialRow48463

noncomputable section

open Elkies28.K28OrdinaryPresentation
open Elkies28.K28SparseRowAssembly
open Elkies28.K28PrimeThree
open Elkies28.RepeatedFibre

local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩

/-- The Kummer--Dedekind prime depends only on the modular factor. -/
theorem primeQ_eq_of_map_eq {K : Type*} [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime] (Q R : ℤ[X])
    (hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ)
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (hR : R.map (Int.castRingHom (ZMod p)) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p)
    (heq : Q.map (Int.castRingHom (ZMod p)) = R.map (Int.castRingHom (ZMod p))) :
    (GeneralKummer.primeQ θ p Q hexp hQ).asIdeal =
      (GeneralKummer.primeQ θ p R hexp hR).asIdeal := by
  have hs : GeneralKummer.primeOverQ θ p Q hexp hQ =
      GeneralKummer.primeOverQ θ p R hexp hR := by
    apply (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp).injective
    apply Subtype.ext
    simpa only [GeneralKummer.primeOverQ, Equiv.apply_symm_apply] using heq
  exact congrArg Subtype.val hs

lemma hA : Int.castRingHom (ZMod 48463) K28Cubic.cubA =
    -3 * ((5956 : ZMod 48463) : ZMod 48463) ^ 2 := by decide

lemma hC : Int.castRingHom (ZMod 48463) K28Cubic.cubC =
    2 * ((5956 : ZMod 48463) : ZMod 48463) ^ 3 := by decide

lemma hr : (3 : ZMod 48463) * (5956 : ZMod 48463) ≠ 0 := by decide

/-- The repeated-factor prime above 48463, definitionally raw column 4899. -/
noncomputable def w : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  RepeatedFibre.w 48463 5956 hA hC Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent

/-- The simple-factor prime above 48463, definitionally raw column 4900. -/
noncomputable def u : HeightOneSpectrum (𝓞 K28Cubic.K) :=
  RepeatedFibre.u 48463 5956 hA hC Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent

/-- The exact maximal-order decomposition `(48463) = w²u`. -/
theorem span_eq_ramified_sq_mul_simple :
    Ideal.span {(48463 : 𝓞 K28Cubic.K)} = w.asIdeal ^ 2 * u.asIdeal := by
  simpa [w, u] using RepeatedFibre.span_eq_ramified_sq_mul_simple
    48463 5956 hA hC Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent hr

/-- The induced ordinary ideal-class relation. -/
theorem classGroupMk_ramified_sq_mul_simple_eq_one :
    w.classGroupMk ^ 2 * u.classGroupMk = 1 := by
  simpa [w, u] using RepeatedFibre.classGroupMk_ramified_sq_mul_simple_eq_one
    48463 5956 hA hC Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent hr

/-- The exceptional scalar row above 48463. -/
theorem ordinaryPi_A_row_134447 :
    ordinaryPi (FullData.A.row (134447 : Fin 149155)) = 0 := by
  have hdecode : decode 131072 32 (FullData.rowCode 134447) =
      [(4899, 4), (4900, 2)] := by decide +kernel
  have hu : UniqueCols [(4899, 4), (4900, 2)] := by decide
  have hb : ∀ e ∈ [(4899, 4), (4900, 2)], e.1 < 92945 := by decide
  have ht0 : rawEntryTerm (4899, 4) =
      (2 : ℤ) • Additive.ofMul w.classGroupMk := by rfl
  have huColumn : u = Elkies28.K28Special.column4900.prime := by
    apply HeightOneSpectrum.ext
    have heq := primeQ_eq_of_map_eq Elkies28.K28PrimeThree.theta 48463
      (RepeatedFibre.Qs 5956) (Elkies28.K28GlobalPrime.linearLift 36551)
      Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent
      (RepeatedFibre.Qs_mem 48463 5956 hA hC)
      (Elkies28.K28GlobalPrime.linearLift_mem 48463 36551 (by decide)) (by
        rw [RepeatedFibre.Qs_map, Elkies28.K28GlobalPrime.linearLift_map]
        ext n <;> simp [coeff_X, coeff_C] <;> split_ifs <;> decide)

    simpa [u, RepeatedFibre.u, RepeatedFibre.simplePrime,
      Elkies28.K28Special.column4900, Elkies28.K28Special.thetaColumn,
      Elkies28.K28Column.ofPrime,
      Elkies28.K28GlobalPrime.prime, Elkies28.K28GlobalPrime.primeOver,
      GeneralKummer.primeQ, GeneralKummer.primeOverQ] using heq
  have ht1 : rawEntryTerm (4900, 2) =
      (1 : ℤ) • Additive.ofMul u.classGroupMk := by
    rw [huColumn]
    rfl
  have hzero : (2 : ℤ) • Additive.ofMul w.classGroupMk +
      ((1 : ℤ) • Additive.ofMul u.classGroupMk + 0) = 0 := by
    calc
      _ = (2 : ℤ) • Additive.ofMul w.classGroupMk +
          (1 : ℤ) • Additive.ofMul u.classGroupMk := by abel
      _ = Additive.ofMul (w.classGroupMk ^ 2 * u.classGroupMk) := by
        simp [two_zsmul, pow_two]
      _ = Additive.ofMul 1 :=
        congrArg Additive.ofMul classGroupMk_ramified_sq_mul_simple_eq_one
      _ = 0 := rfl
  have hrel : ([(4899, 4), (4900, 2)].map rawEntryTerm).sum = 0 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ht0, ht1]
    exact hzero
  exact ordinaryPi_A_of_decoded_entry_sum (134447 : Fin 149155) _ hdecode hu hb hrel

#print sig Elkies28.K28SpecialRow48463.span_eq_ramified_sq_mul_simple
#print sig Elkies28.K28SpecialRow48463.classGroupMk_ramified_sq_mul_simple_eq_one
#print sig Elkies28.K28SpecialRow48463.ordinaryPi_A_row_134447
#print axioms Elkies28.K28SpecialRow48463.span_eq_ramified_sq_mul_simple
#print axioms Elkies28.K28SpecialRow48463.classGroupMk_ramified_sq_mul_simple_eq_one
#print axioms Elkies28.K28SpecialRow48463.ordinaryPi_A_row_134447

end
end Elkies28.K28SpecialRow48463
