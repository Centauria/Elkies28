import NonScalar.SignedRow
import NonScalar.Factorization
import NonScalar.LeadingCoefficient
import K28RawPrincipalRelations

/-! Recover the principal ideal and the signed valuation vector of an actual raw
relation from the complete integral factorizations of its scaled generator and `c1`.
No packed-row identity is assumed by this bridge. -/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors BigOperators

namespace K28NonScalar

section Generic

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {n : ℕ}

/-- The difference of two complete integral principal factorizations is an ordinary
class-group relation, with integer exponents. -/
theorem ordinaryPi_sparseDifference_eq_zero (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (v : Fin n → HeightOneSpectrum R)
    (scaled den : List (Fin n × ℕ)) {x d : R}
    (hscaled : integralPrimePowerProduct v scaled = Ideal.span {x})
    (hden : integralPrimePowerProduct v den = Ideal.span {d}) :
    ordinaryPi v (sparseRow (scaled.map fun p => (p.1, (p.2 : ℤ))) -
      sparseRow (den.map fun p => (p.1, (p.2 : ℤ)))) = 0 := by
  rw [map_sub, ordinaryPi_sparseRow_eq_zero_of_integral K v scaled x hscaled,
    ordinaryPi_sparseRow_eq_zero_of_integral K v den d hden, sub_self]

/-- Split an extended class sum into its retained part and its auxiliary tail. -/
theorem ordinaryPi_split_add {m k : ℕ} (v : Fin (m + k) → HeightOneSpectrum R)
    (e : Fin (m + k) → ℤ) :
    ordinaryPi v e = ordinaryPi (v ∘ Fin.castAdd k) (e ∘ Fin.castAdd k) +
      ordinaryPi (v ∘ Fin.natAdd m) (e ∘ Fin.natAdd m) := by
  simpa only [ordinaryPi, Fintype.linearCombination_apply, Function.comp_apply] using
    Fin.sum_univ_add (fun i => e i • Additive.ofMul (primeClass (v i)))

/-- In the universal exponent lattice the product on a sparse row has exactly the
exponents of the associated finite row, including zero at all other primes. -/
theorem toFinsupp_primePowerProduct (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (v : Fin n → HeightOneSpectrum R) (row : List (Fin n × ℤ)) :
    FractionalIdeal.toFinsupp (primePowerProduct K v row) =
      Elkies28.K28UniversalPrincipalRelations.finiteExponents v (sparseRow row) := by
  induction row with
  | nil =>
    rw [primePowerProduct_nil, sparseRow_nil]
    change Multiplicative.toAdd (FractionalIdeal.factorization (1 : (FractionalIdeal R⁰ K)ˣ)) = _
    rw [map_one]
    simp [Elkies28.K28UniversalPrincipalRelations.finiteExponents]
  | cons p row ih =>
    rw [primePowerProduct_cons]
    have hu : FractionalIdeal.mk0 K (primeIdealNonzero (v p.1)) =
        (FractionalIdeal.unitOfPrime (v p.1) : (FractionalIdeal R⁰ K)ˣ) := Units.ext rfl
    rw [hu]
    change Multiplicative.toAdd (FractionalIdeal.factorization
      (FractionalIdeal.unitOfPrime (v p.1) ^ p.2 * primePowerProduct K v row)) = _
    rw [map_mul, map_zpow, FractionalIdeal.factorization_unitOfPrime]
    change p.2 • Finsupp.single (v p.1) (1 : ℤ) +
      FractionalIdeal.toFinsupp (primePowerProduct K v row) = _
    rw [ih]
    simp only [Elkies28.K28UniversalPrincipalRelations.finiteExponents, sparseRow_cons,
      map_add, Finsupp.mapDomain_add, Finsupp.linearEquivFunOnFinite_symm_single,
      Finsupp.mapDomain_single, Finsupp.smul_single, zsmul_eq_mul, Int.cast_id, mul_one]

omit [IsDedekindDomain R] in
/-- A certificate multiplying a list of actual primes can be used in the indexed
sparse-product interface. -/
theorem integralPrimePowerProduct_eq_primePowerProduct (v : Fin n → HeightOneSpectrum R)
    (xs : List (Fin n × ℕ)) :
    integralPrimePowerProduct v xs = Factorization.primePowerProduct (xs.map fun p => (v p.1, p.2)) := by
  simp only [integralPrimePowerProduct, Factorization.primePowerProduct,
    Factorization.powerProduct, List.map_map, Function.comp_def]

end Generic

section K28

open Elkies28.K28RawPrincipalRelations
open Elkies28.K28Special.Two Elkies28.K28DyadicRelation

local notation "K" => K28Cubic.K
local notation "O" => 𝓞 K28Cubic.K

/-- The actual prime factors of `(c1)`, with no indices attached to the primes. -/
noncomputable def c1PrimePowers : List (HeightOneSpectrum O × ℕ) :=
  [(thetaAddOnePrime, 20), (dyadicThetaPrime, 10),
    (Elkies28.K28Special.column006.prime, 3), (Elkies28.K28Special.column007.prime, 3),
    (Elkies28.K28Special.column005.prime, 3),
    (Elkies28.K28SmallResidueTwo.Seven.vOne, 2), (Elkies28.K28SmallResidueTwo.Seven.vTwo, 2),
    (Elkies28.K28SmallResidueTwo.Eleven.vOne, 1), (Elkies28.K28SmallResidueTwo.Eleven.vTwo, 1),
    (Elkies28.K28SmallResidueTwo.Thirteen.vOne, 2), (Elkies28.K28SmallResidueTwo.Thirteen.vTwo, 2),
    (Elkies28.K28Special.column011.prime, 4), (Elkies28.K28Special.column012.prime, 2),
    (Elkies28.K28Special.column014.prime, 2), (Elkies28.K28Special.column013.prime, 1)]

/-- The explicit factor list really multiplies to the leading-coefficient ideal. -/
theorem c1PrimePowers_factorization :
    Factorization.primePowerProduct c1PrimePowers = Ideal.span {(K28Cubic.c1 : O)} := by
  rw [Elkies28.NonScalar.span_c1_factorization]
  simp only [c1PrimePowers, Factorization.primePowerProduct_cons,
    Factorization.primePowerProduct_nil, pow_one, mul_one, dyadicThetaPrime_asIdeal,
    show thetaAddOnePrime.asIdeal = thetaAddOneIdeal from rfl, mul_assoc]

/-- A certificate can identify its denominator entries with the actual factors of `(c1)`
in any order. -/
theorem integralPrimePowerProduct_eq_span_c1_of_perm {n : ℕ}
    (v : Fin n → HeightOneSpectrum O) (den : List (Fin n × ℕ))
    (hden : (den.map fun p => (v p.1, p.2)).Perm c1PrimePowers) :
    integralPrimePowerProduct v den = Ideal.span {(K28Cubic.c1 : O)} := by
  rw [← c1PrimePowers_factorization, integralPrimePowerProduct_eq_primePowerProduct]
  unfold Factorization.primePowerProduct Factorization.powerProduct
  exact ((hden.map fun p => (p.1.asIdeal, p.2)).map fun p => p.1 ^ p.2).prod_eq

private theorem scaledRaw_div_c1 (a b : ℤ) :
    algebraMap O K (Elkies28.K28RowSixteen.scaledRaw a b) /
      algebraMap O K (K28Cubic.c1 : O) = rawElement a b := by
  rw [map_intCast]
  change ((Elkies28.K28RowSixteen.scaledRaw a b : O) : K) / (K28Cubic.c1 : K) = _
  rw [coe_scaledRaw, mul_div_cancel_left₀ _ c1_ne_zero]

/-- Clear the actual leading-coefficient factorization from a sparse signed row.
The retained row can use fewer indices than the integral numerator or denominator. -/
theorem rawPrimePowerProduct_eq_of_scaled_and_c1 {m n : ℕ}
    (v : Fin n → HeightOneSpectrum O) (f : Fin m → Fin n)
    (row : List (Fin m × ℤ)) (den scaled : List (Fin n × ℕ)) (a b : ℤ)
    (hmerge : addPows (row.map fun p => (f p.1, p.2)) (den.map fun p => (p.1, (p.2 : ℤ))) =
      scaled.map fun p => (p.1, (p.2 : ℤ)))
    (hscaled : integralPrimePowerProduct v scaled = Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b})
    (hden : integralPrimePowerProduct v den = Ideal.span {(K28Cubic.c1 : O)}) :
    (primePowerProduct K (v ∘ f) row : FractionalIdeal O⁰ K) =
      FractionalIdeal.spanSingleton O⁰ (rawElement a b) := by
  rw [← scaledRaw_div_c1 a b]
  exact primePowerProduct_eq_spanSingleton_div_of_map_index_addPows K v f row den scaled
    hmerge hscaled hden

/-- Exact principal valuations of the raw element are the difference of the two sparse
integral factorization vectors, as a finitely supported function on all actual primes. -/
theorem rawPrincipalExponents_eq_of_scaled_and_c1 {n : ℕ}
    (v : Fin n → HeightOneSpectrum O) (den scaled : List (Fin n × ℕ))
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hscaled : integralPrimePowerProduct v scaled = Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b})
    (hden : integralPrimePowerProduct v den = Ideal.span {(K28Cubic.c1 : O)}) :
    rawPrincipalExponents a b hab =
      Elkies28.K28UniversalPrincipalRelations.finiteExponents v
        (sparseRow (scaled.map fun p => (p.1, (p.2 : ℤ)))) -
      Elkies28.K28UniversalPrincipalRelations.finiteExponents v
        (sparseRow (den.map fun p => (p.1, (p.2 : ℤ)))) := by
  let N := primePowerProduct K v (scaled.map fun p => (p.1, (p.2 : ℤ)))
  let D := primePowerProduct K v (den.map fun p => (p.1, (p.2 : ℤ)))
  have hquot : toPrincipalIdeal O K (rawUnit a b hab) = N / D := by
    apply Units.ext
    simp only [coe_toPrincipalIdeal, coe_rawUnit, Units.val_div_eq_div_val, N, D,
      coe_primePowerProduct_natCast, hscaled, hden, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_div_spanSingleton, scaledRaw_div_c1]
  change FractionalIdeal.toFinsupp (toPrincipalIdeal O K (rawUnit a b hab)) = _
  rw [hquot]
  change Multiplicative.toAdd (FractionalIdeal.factorization (N / D)) = _
  rw [map_div]
  change FractionalIdeal.toFinsupp N - FractionalIdeal.toFinsupp D = _
  dsimp only [N, D]
  rw [toFinsupp_primePowerProduct K, toFinsupp_primePowerProduct K]

/-- A merged sparse certificate determines the raw principal exponent vector, with
zero multiplicities away from the retained product. -/
theorem rawPrincipalExponents_eq_finiteExponents_of_scaled_and_c1 {m n : ℕ}
    (v : Fin n → HeightOneSpectrum O) (f : Fin m → Fin n)
    (row : List (Fin m × ℤ)) (den scaled : List (Fin n × ℕ))
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (hmerge : addPows (row.map fun p => (f p.1, p.2)) (den.map fun p => (p.1, (p.2 : ℤ))) =
      scaled.map fun p => (p.1, (p.2 : ℤ)))
    (hscaled : integralPrimePowerProduct v scaled = Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b})
    (hden : integralPrimePowerProduct v den = Ideal.span {(K28Cubic.c1 : O)}) :
    rawPrincipalExponents a b hab =
      Elkies28.K28UniversalPrincipalRelations.finiteExponents (v ∘ f) (sparseRow row) := by
  have hfac := rawPrimePowerProduct_eq_of_scaled_and_c1 v f row den scaled a b
    hmerge hscaled hden
  apply Finsupp.ext
  intro q
  rw [rawPrincipalExponents_apply, ← hfac, ← FractionalIdeal.toFinsupp_apply,
    toFinsupp_primePowerProduct K]

/-- A merged certificate gives a relation on the retained ordinary presentation.
For a concrete packed row, use its separately certified equality with `sparseRow row`. -/
theorem ordinaryPi_sparseRow_eq_zero_of_scaled_and_c1 {m n : ℕ}
    (v : Fin n → HeightOneSpectrum O) (f : Fin m → Fin n)
    (row : List (Fin m × ℤ)) (den scaled : List (Fin n × ℕ)) (a b : ℤ)
    (hmerge : addPows (row.map fun p => (f p.1, p.2)) (den.map fun p => (p.1, (p.2 : ℤ))) =
      scaled.map fun p => (p.1, (p.2 : ℤ)))
    (hscaled : integralPrimePowerProduct v scaled = Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b})
    (hden : integralPrimePowerProduct v den = Ideal.span {(K28Cubic.c1 : O)}) :
    ordinaryPi (v ∘ f) (sparseRow row) = 0 :=
  ordinaryPi_sparseRow_eq_zero_of_spanSingleton K (v ∘ f) row (rawElement a b)
    (rawPrimePowerProduct_eq_of_scaled_and_c1 v f row den scaled a b hmerge hscaled hden)

end K28

end K28NonScalar

#print axioms K28NonScalar.c1PrimePowers_factorization
#print axioms K28NonScalar.rawPrincipalExponents_eq_of_scaled_and_c1
#print axioms K28NonScalar.rawPrincipalExponents_eq_finiteExponents_of_scaled_and_c1
#print axioms K28NonScalar.ordinaryPi_sparseRow_eq_zero_of_scaled_and_c1
