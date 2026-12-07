import P11Aggregate
import PowerIdentity
import K28EvennessPrime11Two

set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Polynomial hiding eta
open NumberField IsDedekindDomain UniqueFactorizationMonoid Module
open scoped nonZeroDivisors
namespace Elkies28.ElevenFibreFinal
open Elkies28.K28EtaGenerator Elkies28.K28SmallResidueTwo Elkies28.K28KummerWitnessData
noncomputable section

/-- The exact common power-basis scaling.  It is already nonzero in K, and its
powers over even-length rows are globally squares, so no spurious local-unit
square theorem is needed for the scaling factor. -/
lemma theta_power_basis_identity_int :
    algebraMap ℤ (𝓞 K28Cubic.K) EtaD * K28PrimeThree.theta =
      algebraMap ℤ (𝓞 K28Cubic.K) EtaC +
        algebraMap ℤ (𝓞 K28Cubic.K) EtaB * eta + eta^2 := by
  apply RingOfIntegers.coe_injective (K := K28Cubic.K)
  change (EtaD:K28Cubic.K) * AdjoinRoot.root K28Cubic.hQ =
    EtaC + EtaB*xi + xi^2
  exact eta_theta_identity

lemma integralFactor_eq_linear (a : ℤ) (n : ℕ) :
    integralFactor a n =
      algebraMap ℤ (𝓞 K28Cubic.K) (a*K28Cubic.c1-((n:ℤ)+1)*K28Cubic.k) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((n:ℤ)+1)) * K28PrimeThree.theta := by
  apply NumberField.RingOfIntegers.coe_injective
  change (integralFactor a n : K28Cubic.K) =
    (algebraMap (𝓞 K28Cubic.K) K28Cubic.K)
      (algebraMap ℤ (𝓞 K28Cubic.K) (a*K28Cubic.c1-((n:ℤ)+1)*K28Cubic.k) +
        algebraMap ℤ (𝓞 K28Cubic.K) (-((n:ℤ)+1)) * K28PrimeThree.theta)
  rw [coe_integralFactor_value]
  simp only [map_add,map_mul, ← IsScalarTower.algebraMap_apply ℤ (𝓞 K28Cubic.K) K28Cubic.K,
    algebraMap_int_eq,eq_intCast,map_intCast,K28PrimeThree.theta_coe]
  push_cast
  ring

def scaledFactor (a : ℤ) (n : ℕ) : 𝓞 K28Cubic.K :=
  algebraMap ℤ (𝓞 K28Cubic.K) (EtaD*(a*K28Cubic.c1-((n:ℤ)+1)*K28Cubic.k)) +
    algebraMap ℤ (𝓞 K28Cubic.K) (-((n:ℤ)+1)) *
      (algebraMap ℤ (𝓞 K28Cubic.K) EtaC + algebraMap ℤ (𝓞 K28Cubic.K) EtaB * eta + eta^2)

lemma scaledFactor_eq (a : ℤ) (n : ℕ) :
    scaledFactor a n = integralFactor a n * algebraMap ℤ _ EtaD := by
  rw [integralFactor_eq_linear]
  simp only [scaledFactor]
  rw [← theta_power_basis_identity_int]
  simp only [map_add,map_sub,map_mul,map_natCast,map_ofNat]
  ring

@[simp] lemma scaledIntegralProduct_eq (data : List (ℤ × ℕ)) :
    (data.map (fun x => scaledFactor x.1 x.2)).prod =
      integralProduct data * algebraMap ℤ (𝓞 K28Cubic.K) EtaD ^ data.length := by
  induction data with
  | nil => simp [integralProduct]
  | cons z zs ih =>
    simp only [List.map_cons,List.prod_cons,integralProduct,List.length_cons,scaledFactor_eq] at *
    rw [ih,pow_succ]
    ring

/-- Original integer norm, with the tracked norm_linear sign verified explicitly. -/
def factorNorm (a : ℤ) (n : ℕ) : ℤ :=
  let b := -((n:ℤ)+1)
  (a*K28Cubic.c1-((n:ℤ)+1)*K28Cubic.k)^3 +
    K28Cubic.cubA*(a*K28Cubic.c1-((n:ℤ)+1)*K28Cubic.k)*b^2 -
    K28Cubic.cubC*b^3

lemma factorNorm_eq (a : ℤ) (n : ℕ) :
    Algebra.norm ℤ (integralFactor a n) = factorNorm a n := by
  rw [integralFactor_eq_linear]
  exact Elkies28.K28Evenness.Prime11Two.norm_linear _ _

lemma factorNorm_linear_eq (a : ℤ) (n : ℕ) :
    factorNorm a n =
      let A := a*K28Cubic.c1-((n:ℤ)+1)*K28Cubic.k
      let b := -((n:ℤ)+1)
      A^3+K28Cubic.cubA*A*b^2-K28Cubic.cubC*b^3 := rfl

/-- Eta=-3 at the genuine degree-one prime. -/
def oneDigit (a : ℤ) (n : ℕ) : ℤ :=
  EtaD * (a*K28Cubic.c1-((n:ℤ)+1)*K28Cubic.k) -
    ((n:ℤ)+1)*(EtaC-3*EtaB+9)

lemma scaledFactor_one_sub_mem (a : ℤ) (n : ℕ) :
    scaledFactor a n - algebraMap ℤ _ (oneDigit a n) ∈ vOne.asIdeal := by
  have heq : scaledFactor a n - algebraMap ℤ _ (oneDigit a n) =
      algebraMap ℤ _ (-((n:ℤ)+1)) * (eta+3) *
        (eta+algebraMap ℤ _ EtaB-3) := by
    simp only [scaledFactor,oneDigit,map_add,map_sub,map_mul,map_neg,map_one,map_ofNat]
    push_cast
    ring
  rw [heq]
  exact vOne.asIdeal.mul_mem_right _
    (vOne.asIdeal.mul_mem_left _ eta_add_three_mem)

/-- A normalized row at the genuine quadratic place.  Its two residue
coefficients record the actual local unit; a global norm may also be divisible
by eleven because of a different place in the fibre. -/
structure TwoRow where
  a : ℤ
  n : ℕ
  e : ℕ
  d0 : ℤ
  d1 : ℤ
  deriving Repr

namespace TwoRow
@[simp] def b (x : TwoRow) : ℤ := (x.n : ℤ)+1
@[simp] def A (x : TwoRow) : ℤ := x.a*K28Cubic.c1-x.b*K28Cubic.k
@[simp] def R0 (x : TwoRow) : ℤ := EtaD*x.A-x.b*EtaC+2*x.b
@[simp] def R1 (x : TwoRow) : ℤ := -x.b*EtaB+9*x.b
@[simp] def digit (x : TwoRow) : 𝓞 K28Cubic.K :=
  algebraMap ℤ _ x.d0 + algebraMap ℤ _ x.d1 * eta
@[simp] def rowsDigit (xs : List TwoRow) : 𝓞 K28Cubic.K := (xs.map digit).prod

/-- Exact row normalization, modulo Qtwo, without any scalar residue for eta. -/
lemma mem (x : TwoRow)
    (h : (x.e = 0 ∧ x.d0=x.R0 ∧ x.d1=x.R1) ∨
      (x.e = 1 ∧ (11:ℤ) ∣ x.R0 ∧ (11:ℤ) ∣ x.R1 ∧
        x.d0=x.R0/11-9*x.b ∧ x.d1=x.R1/11-2*x.b ∧
        ¬ ((11:ℤ) ∣ x.d0 ∧ (11:ℤ) ∣ x.d1))) :
    scaledFactor x.a x.n - (11:𝓞 K28Cubic.K)^x.e * x.digit ∈
      vTwo.asIdeal^(x.e+1) := by
  rcases h with ⟨he,h0,h1⟩ | ⟨he,hR0,hR1,hd0,hd1,hd⟩
  · have heq : scaledFactor x.a x.n - (11:𝓞 K28Cubic.K)^x.e * x.digit =
        algebraMap ℤ _ (-x.b) * (eta^2+9*eta+2) := by
      simp only [he,h0,h1,pow_zero,one_mul,digit,R0,R1,A,b,
        scaledFactor,map_add,map_sub,map_mul,map_neg,map_one,map_ofNat]
      push_cast
      ring
    simp only [he,pow_zero,one_mul,Nat.zero_add,pow_one] at heq ⊢
    rw [heq]
    exact vTwo.asIdeal.mul_mem_left _ etaQ_mem
  · obtain ⟨q0,hq0⟩ := hR0
    obtain ⟨q1,hq1⟩ := hR1
    have hq0' : x.R0/11 = q0 := by rw [hq0]; norm_num
    have hq1' : x.R1/11 = q1 := by rw [hq1]; norm_num
    have hd0' : x.d0 = q0-9*x.b := by rw [hd0,hq0']
    have hd1' : x.d1 = q1-2*x.b := by rw [hd1,hq1']
    have heq : scaledFactor x.a x.n - (11:𝓞 K28Cubic.K)^x.e * x.digit =
        algebraMap ℤ _ (-x.b) * ((eta^2+9*eta+2)-11*(9+2*eta)) := by
      simp only [he,hd0',hd1',pow_one,digit,A,b,scaledFactor,
        map_add,map_sub,map_mul,map_neg,map_one,map_ofNat]
      have hq0k := congrArg (algebraMap ℤ (𝓞 K28Cubic.K)) hq0
      have hq1k := congrArg (algebraMap ℤ (𝓞 K28Cubic.K)) hq1
      simp only [R0,R1,A,b,map_add,map_sub,map_mul,map_neg,map_ofNat] at hq0k hq1k
      push_cast at hq0k hq1k ⊢
      linear_combination hq0k + eta*hq1k
    simp only [he,pow_one] at heq ⊢
    rw [heq]
    exact (vTwo.asIdeal^2).mul_mem_left _ etaQ_sub_eleven_unit_mem
end TwoRow

@[simp] def twoB (a : ℤ) (n : ℕ) : ℤ := (n : ℤ)+1
@[simp] def twoR0 (a : ℤ) (n : ℕ) : ℤ :=
  EtaD*(a*K28Cubic.c1-twoB a n*K28Cubic.k)-twoB a n*EtaC+2*twoB a n
@[simp] def twoR1 (a : ℤ) (n : ℕ) : ℤ :=
  -twoB a n*EtaB+9*twoB a n

def twoRow (a : ℤ) (n : ℕ) : TwoRow :=
  if (11:ℤ) ∣ twoR0 a n ∧ (11:ℤ) ∣ twoR1 a n then
    ⟨a,n,1,twoR0 a n/11-9*twoB a n,twoR1 a n/11-2*twoB a n⟩
  else ⟨a,n,0,twoR0 a n,twoR1 a n⟩

/-- A local normalized-row certificate.  Nonzero residue is checked in the
actual quadratic residue algebra, not by divisibility of the global norm. -/
def normCertificate (a : ℤ) (n : ℕ) : Prop :=
  ¬ ((11 : ℤ) ∣ (twoRow a n).d0 ∧ (11 : ℤ) ∣ (twoRow a n).d1)

lemma twoRow_mem (a : ℤ) (n : ℕ) (hn : normCertificate a n) :
    let x := twoRow a n
    scaledFactor a n - (11:𝓞 K28Cubic.K)^x.e * x.digit ∈
      vTwo.asIdeal^(x.e+1) := by
  change scaledFactor a n - (11:𝓞 K28Cubic.K)^((twoRow a n).e) * (twoRow a n).digit ∈
    vTwo.asIdeal^((twoRow a n).e+1)
  by_cases h : (11:ℤ) ∣ twoR0 a n ∧ (11:ℤ) ∣ twoR1 a n
  · unfold normCertificate twoRow at hn
    rw [if_pos h] at hn
    unfold twoRow
    rw [if_pos h]
    apply TwoRow.mem
    right
    refine ⟨rfl, ?_, ?_, rfl, rfl, hn⟩
    · simpa only [TwoRow.R0,TwoRow.A,TwoRow.b,twoB,twoR0] using h.1
    · simpa only [TwoRow.R1,TwoRow.b,twoB,twoR1] using h.2
  · unfold twoRow
    rw [if_neg h]
    apply TwoRow.mem
    left
    exact ⟨rfl,rfl,rfl⟩

end
end Elkies28.ElevenFibreFinal
