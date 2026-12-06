import K28UniversalPrincipalRelations
import K28RowSixteen

/-!
# Raw Elkies28 principal-relation producers

The literal relation input `a + b * alpha` is interpreted in the translated
cubic model by `alpha = -(theta + k)/c1`. We prove nonvanishing for every
nonzero integer pair and obtain its full prime-exponent class relation from
principal fractional-ideal factorization.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid
open scoped nonZeroDivisors

namespace Elkies28.K28RawPrincipalRelations

noncomputable section

open Elkies28.K28PrimeThree
open Elkies28.K28UniversalPrincipalRelations

/-- The original nonmonic raw-model generator in the translated K28 field. -/
def rawAlpha : K28Cubic.K :=
  -((theta : K28Cubic.K) + (K28Cubic.k : K28Cubic.K)) /
    (K28Cubic.c1 : K28Cubic.K)

/-- The field element encoded by the first two fields of a raw relation row. -/
def rawElement (a b : ℤ) : K28Cubic.K :=
  (a : K28Cubic.K) + (b : K28Cubic.K) * rawAlpha

lemma c1_ne_zero : (K28Cubic.c1 : K28Cubic.K) ≠ 0 := by
  norm_num [K28Cubic.c1]

/-- Clearing denominators gives exactly the integral scaling already used
for bounded row semantics. -/
theorem c1_mul_rawElement (a b : ℤ) :
    (K28Cubic.c1 : K28Cubic.K) * rawElement a b =
      ((a * K28Cubic.c1 - b * K28Cubic.k : ℤ) : K28Cubic.K) -
        (b : K28Cubic.K) * (theta : K28Cubic.K) := by
  rw [rawElement, rawAlpha]
  push_cast
  field_simp [c1_ne_zero]
  have hc : (K28Cubic.c1 : K28Cubic.K) * (K28Cubic.c1 : K28Cubic.K)⁻¹ = 1 :=
    mul_inv_cancel₀ c1_ne_zero
  linear_combination
    (-(b : K28Cubic.K) * (theta : K28Cubic.K) -
      (b : K28Cubic.K) * (K28Cubic.k : K28Cubic.K)) * hc

/-- The denominator-cleared raw element is exactly the coercion of the
accepted integral `scaledRaw` construction, for every coefficient pair. -/
theorem coe_scaledRaw (a b : ℤ) :
    ((Elkies28.K28RowSixteen.scaledRaw a b : 𝓞 K28Cubic.K) : K28Cubic.K) =
      (K28Cubic.c1 : K28Cubic.K) * rawElement a b := by
  rw [c1_mul_rawElement]
  simp [Elkies28.K28RowSixteen.scaledRaw]

/-- Every nonzero coefficient pair gives a nonzero raw-model field element.
The proof uses linear independence of `1` and `theta`, not a norm audit. -/
theorem rawElement_ne_zero {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    rawElement a b ≠ 0 := by
  intro hzero
  have hs : ((a * K28Cubic.c1 - b * K28Cubic.k : ℤ) : K28Cubic.K) -
      (b : K28Cubic.K) * (theta : K28Cubic.K) = 0 := by
    rw [← c1_mul_rawElement, hzero, mul_zero]
  have hcomp : LinearIndependent ℚ (cubicBasis ∘ ![0, 1]) :=
    cubicBasis.linearIndependent.comp ![0, 1] (by decide)
  have heq : (cubicBasis ∘ ![0, 1]) = ![cubicBasis 0, cubicBasis 1] := by
    funext i
    fin_cases i <;> rfl
  have hli : LinearIndependent ℚ ![cubicBasis 0, cubicBasis 1] := by
    rw [← heq]
    exact hcomp
  have hz : ((a * K28Cubic.c1 - b * K28Cubic.k : ℤ) : ℚ) • cubicBasis 0 +
      (-(b : ℚ)) • cubicBasis 1 = 0 := by
    simpa [cubicBasis_apply, Algebra.smul_def, sub_eq_add_neg] using hs
  have hbq : (-(b : ℚ)) = 0 := (hli.eq_zero_of_pair hz).2
  have hb : b = 0 := by exact_mod_cast (neg_eq_zero.mp hbq)
  have hac : a * K28Cubic.c1 = 0 := by
    have hq := (hli.eq_zero_of_pair hz).1
    rw [hb] at hq
    simp only [zero_mul, sub_zero] at hq
    exact_mod_cast hq
  have ha : a = 0 :=
    (mul_eq_zero.mp hac).resolve_right (by norm_num [K28Cubic.c1])
  exact hab.elim (fun h => h ha) (fun h => h hb)

/-- A raw relation generator as a unit of the fraction field. -/
noncomputable def rawUnit (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) : K28Cubic.Kˣ :=
  Units.mk0 (rawElement a b) (rawElement_ne_zero hab)

/-- The nonzero leading coefficient as a field unit. -/
noncomputable def c1Unit : K28Cubic.Kˣ :=
  Units.mk0 (K28Cubic.c1 : K28Cubic.K) c1_ne_zero

/-- The integrally scaled generator as a field unit. -/
noncomputable def scaledRawUnit (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) : K28Cubic.Kˣ :=
  c1Unit * rawUnit a b hab

@[simp] theorem coe_rawUnit (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (rawUnit a b hab : K28Cubic.K) = rawElement a b := rfl

@[simp] theorem coe_scaledRawUnit (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    (scaledRawUnit a b hab : K28Cubic.K) =
      (K28Cubic.c1 : K28Cubic.K) * rawElement a b := rfl

/-- The complete, finitely supported valuation vector of a raw relation. -/
noncomputable def rawPrincipalExponents (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    HeightOneSpectrum (𝓞 K28Cubic.K) →₀ ℤ :=
  principalExponents (rawUnit a b hab)

@[simp] theorem rawPrincipalExponents_apply (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    rawPrincipalExponents a b hab v =
      FractionalIdeal.count K28Cubic.K v
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (rawElement a b)) := by
  simp [rawPrincipalExponents]

/-- Every raw generator, including one with negative fractional valuations,
produces a genuine ordinary ideal-class relation. -/
theorem rawPrincipalExponents_mem_ker (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    rawPrincipalExponents a b hab ∈
      LinearMap.ker (universalPi (R := 𝓞 K28Cubic.K)) := by
  exact principalExponents_mem_ker (rawUnit a b hab)

/-- The exponent vector of the integrally scaled principal ideal. -/
noncomputable def scaledRawExponents (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    HeightOneSpectrum (𝓞 K28Cubic.K) →₀ ℤ :=
  principalExponents (scaledRawUnit a b hab)

/-- The scaled unit spans precisely the coercion of the genuine integral
principal ideal `Ideal.span {scaledRaw a b}`. -/
theorem spanSingleton_scaledRawUnit (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (scaledRawUnit a b hab : K28Cubic.K) =
      ((Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b} : Ideal (𝓞 K28Cubic.K)) :
        FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) := by
  rw [FractionalIdeal.coeIdeal_span_singleton, coe_scaledRawUnit]
  exact congrArg _ (coe_scaledRaw a b).symm

@[simp] theorem scaledRawExponents_apply (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (v : HeightOneSpectrum (𝓞 K28Cubic.K)) :
    scaledRawExponents a b hab v =
      FractionalIdeal.count K28Cubic.K v
        ((Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b} : Ideal (𝓞 K28Cubic.K)) :
          FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) := by
  rw [scaledRawExponents, principalExponents_apply, spanSingleton_scaledRawUnit]

/-- The integral principal ideal supplies an ordinary class relation too. -/
theorem scaledRawExponents_mem_ker (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    scaledRawExponents a b hab ∈
      LinearMap.ker (universalPi (R := 𝓞 K28Cubic.K)) := by
  exact principalExponents_mem_ker (scaledRawUnit a b hab)

/-- If the literal finite row is exactly the raw principal valuation vector,
then it lies in the kernel of the ordinary finite-family presentation map. -/
theorem raw_row_mem_ker_finitePi {ι : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) (row : ι → ℤ)
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hrow : rawPrincipalExponents a b hab = finiteExponents prime row) :
    row ∈ LinearMap.ker (finitePi prime) := by
  exact finitePi_eq_zero_of_principalExponents_eq prime row (rawUnit a b hab) hrow

/-- A full prime-power factorization of the literal raw principal ideal is a
sufficient certificate for the corresponding literal finite relation row.
This packages exactly the semantic content needed from an HNF replay. -/
theorem raw_row_mem_ker_finitePi_of_factorization {ι : Type*} [Fintype ι]
    (prime : ι → HeightOneSpectrum (𝓞 K28Cubic.K)) (row : ι → ℤ)
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hfac : FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (rawElement a b) =
      (finiteExponents prime row).prod
        (fun v n => (v.asIdeal : FractionalIdeal (𝓞 K28Cubic.K)⁰ K28Cubic.K) ^ n)) :
    row ∈ LinearMap.ker (finitePi prime) := by
  apply raw_row_mem_ker_finitePi prime row a b hab
  exact principalExponents_eq_of_factorization (rawUnit a b hab) _ hfac

/-- Scalar rows are a special case of the raw construction. -/
theorem scalarPrincipalExponents_mem_ker (p : ℤ) (hp : p ≠ 0) :
    rawPrincipalExponents p 0 (Or.inl hp) ∈
      LinearMap.ker (universalPi (R := 𝓞 K28Cubic.K)) := by
  exact rawPrincipalExponents_mem_ker p 0 (Or.inl hp)

end
end Elkies28.K28RawPrincipalRelations

#print sig Elkies28.K28RawPrincipalRelations.rawAlpha
#print sig Elkies28.K28RawPrincipalRelations.rawElement
#print sig Elkies28.K28RawPrincipalRelations.c1_mul_rawElement
#print sig Elkies28.K28RawPrincipalRelations.rawElement_ne_zero
#print sig Elkies28.K28RawPrincipalRelations.rawPrincipalExponents
#print sig Elkies28.K28RawPrincipalRelations.rawPrincipalExponents_apply
#print sig Elkies28.K28RawPrincipalRelations.rawPrincipalExponents_mem_ker
#print sig Elkies28.K28RawPrincipalRelations.raw_row_mem_ker_finitePi
#print sig Elkies28.K28RawPrincipalRelations.scalarPrincipalExponents_mem_ker
#print axioms Elkies28.K28RawPrincipalRelations.c1_mul_rawElement
#print axioms Elkies28.K28RawPrincipalRelations.rawElement_ne_zero
#print axioms Elkies28.K28RawPrincipalRelations.rawPrincipalExponents_mem_ker
#print axioms Elkies28.K28RawPrincipalRelations.raw_row_mem_ker_finitePi
#print axioms Elkies28.K28RawPrincipalRelations.scalarPrincipalExponents_mem_ker

#print sig Elkies28.K28RawPrincipalRelations.coe_scaledRaw
#print sig Elkies28.K28RawPrincipalRelations.scaledRawUnit
#print sig Elkies28.K28RawPrincipalRelations.spanSingleton_scaledRawUnit
#print sig Elkies28.K28RawPrincipalRelations.scaledRawExponents_apply
#print sig Elkies28.K28RawPrincipalRelations.scaledRawExponents_mem_ker
#print axioms Elkies28.K28RawPrincipalRelations.coe_scaledRaw
#print axioms Elkies28.K28RawPrincipalRelations.spanSingleton_scaledRawUnit
#print axioms Elkies28.K28RawPrincipalRelations.scaledRawExponents_mem_ker

#print sig Elkies28.K28RawPrincipalRelations.raw_row_mem_ker_finitePi_of_factorization
#print axioms Elkies28.K28RawPrincipalRelations.raw_row_mem_ker_finitePi_of_factorization
