import K28SmallResidueEleven
import K28OddUnitSquare
import K28KummerWitnessData
import K28SquareAtPrecision
open Polynomial hiding eta
open NumberField IsDedekindDomain UniqueFactorizationMonoid Module
open scoped nonZeroDivisors
namespace Elkies28.ElevenFibreFinal
noncomputable section
open Elkies28.K28PrimeThree Elkies28.K28EtaGenerator
open Elkies28.K28SmallResidueTwo
open Elkies28.K28ActualKummerCharacter Elkies28.K28KummerWitnessData
abbrev vOne : HeightOneSpectrum (𝓞 K28Cubic.K) := Eleven.vOne
abbrev vTwo : HeightOneSpectrum (𝓞 K28Cubic.K) := Eleven.vTwo
instance instOneLiesOver : vOne.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) := Eleven.primeOne.2.2
instance instTwoLiesOver : vTwo.asIdeal.LiesOver (Ideal.span {(11 : ℤ)}) := Eleven.primeTwo.2.2
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
lemma intOne_mem (a : ℤ) (h : (11 : ℤ) ∣ a) : algebraMap ℤ (𝓞 K28Cubic.K) a ∈ vOne.asIdeal := by
  obtain ⟨c,rfl⟩ := h
  rw [map_mul]
  exact vOne.asIdeal.mul_mem_right _ (Ideal.mem_of_liesOver vOne.asIdeal
    (Ideal.span {(11 : ℤ)}) (11 : ℤ) |>.mp (Ideal.subset_span (Set.mem_singleton _)))
lemma intTwo_mem (a : ℤ) (h : (11 : ℤ) ∣ a) : algebraMap ℤ (𝓞 K28Cubic.K) a ∈ vTwo.asIdeal := by
  obtain ⟨c,rfl⟩ := h
  rw [map_mul]
  exact vTwo.asIdeal.mul_mem_right _ (Ideal.mem_of_liesOver vTwo.asIdeal
    (Ideal.span {(11 : ℤ)}) (11 : ℤ) |>.mp (Ideal.subset_span (Set.mem_singleton _)))
lemma eta_add_three_mem : eta + 3 ∈ vOne.asIdeal := by
  rw [Eleven.vOne_eq_span]
  exact Ideal.subset_span (by simp [Eleven.Qone, aeval_def])
lemma etaQ_mem : eta^2+9*eta+2 ∈ vTwo.asIdeal := by
  rw [Eleven.vTwo_eq_span]
  exact Ideal.subset_span (by simp [Eleven.Qtwo, aeval_def])
lemma etaQ_sub_eleven_unit_mem :
    (eta^2+9*eta+2)-11*(9+2*eta) ∈ vTwo.asIdeal^2 := by
  let T : 𝓞 K28Cubic.K := 10+9*eta
  let H : 𝓞 K28Cubic.K := -eta^2 + ((qB-29)/11 : ℤ)*eta + ((qC-6)/11 : ℤ)
  let Q : 𝓞 K28Cubic.K := eta^2+9*eta+2
  have hQ : Q ∈ vTwo.asIdeal := by exact etaQ_mem
  have hH : H-(10+3*eta) ∈ vTwo.asIdeal := by
    have heq : H-(10+3*eta) = -Q +
        algebraMap ℤ (𝓞 K28Cubic.K) ((qB-29)/11+6)*eta +
        algebraMap ℤ (𝓞 K28Cubic.K) ((qC-6)/11-8) := by
      dsimp [H,Q]; push_cast; ring
    rw [heq]
    exact vTwo.asIdeal.add_mem (vTwo.asIdeal.add_mem (vTwo.asIdeal.neg_mem hQ)
      (vTwo.asIdeal.mul_mem_right _ (intTwo_mem _ (by norm_num [qB]))))
      (intTwo_mem _ (by norm_num [qC]))
  have ht : T*(eta+3)-1 ∈ vTwo.asIdeal := by
    have heq : T*(eta+3)-1 = 9*Q-algebraMap ℤ (𝓞 K28Cubic.K) 44*eta + 11 := by
      dsimp [T,Q]; ring
    rw [heq]
    exact vTwo.asIdeal.add_mem (vTwo.asIdeal.sub_mem (vTwo.asIdeal.mul_mem_left _ hQ)
      (by convert Ideal.mul_mem_left vTwo.asIdeal eta (intTwo_mem 44 ⟨4,by norm_num⟩) using 1 <;> ring)) (by
        simpa using intTwo_mem (11 : ℤ) (dvd_refl 11))
  have hqzero : (eta+3)*Q+11*H = 0 := by
    have hroot : eta^3 + eta^2 + (qB:𝓞 K28Cubic.K)*eta + qC = 0 := by
      apply RingOfIntegers.coe_injective (K := K28Cubic.K)
      change ((eta : K28Cubic.K))^3+((eta : K28Cubic.K))^2+
        qB*(eta : K28Cubic.K)+qC = 0
      simpa [K28EtaGenerator.qA] using root_q_xi
    dsimp [H,Q]
    norm_num [qB,qC] at hroot ⊢
    push_cast
    linear_combination hroot
  have heq : Q-11*(9+2*eta) = (1-T*(eta+3))*Q - 11*(T*(H-(10+3*eta))) -
      121*(5-11*eta) - 297*Q := by dsimp [Q,T,H] at hqzero ⊢; linear_combination T * hqzero
  have hp : (11 : 𝓞 K28Cubic.K) ∈ vTwo.asIdeal := by
    simpa using intTwo_mem (11:ℤ) (dvd_refl _)
  have hfirst : (1-T*(eta+3))*Q ∈ vTwo.asIdeal^2 := by
    rw [pow_two]
    apply Ideal.mul_mem_mul ?_ hQ
    convert vTwo.asIdeal.neg_mem ht using 1 <;> ring
  have hsecond : 11*(T*(H-(10+3*eta))) ∈ vTwo.asIdeal^2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hp (vTwo.asIdeal.mul_mem_left T hH)
  have hthird : 121*(5-11*eta) ∈ vTwo.asIdeal^2 := by
    have hmul : (11:𝓞 K28Cubic.K)*11 ∈ vTwo.asIdeal^2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul hp hp
    convert (vTwo.asIdeal^2).mul_mem_left (5-11*eta) hmul using 1 <;> ring
  have hfourth : 297*Q ∈ vTwo.asIdeal^2 := by
    have ha : (297 : 𝓞 K28Cubic.K) ∈ vTwo.asIdeal := by
      simpa using intTwo_mem (297:ℤ) ⟨27,by norm_num⟩
    rw [pow_two]; exact Ideal.mul_mem_mul ha hQ
  rw [heq]
  exact (vTwo.asIdeal^2).sub_mem ((vTwo.asIdeal^2).sub_mem ((vTwo.asIdeal^2).sub_mem hfirst hsecond) hthird) hfourth
#print axioms etaQ_mem
#print axioms etaQ_sub_eleven_unit_mem
end
end Elkies28.ElevenFibreFinal
