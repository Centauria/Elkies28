import NonScalar.ClassRowFinal
import NonScalar.ScaledFactorization

/-!
# Generic sparse rows with scaled factorization certificates

`RowScaledCertificate` packages exactly the data needed by the scaled-row
argument.  Both the sparse row dimension and the extended place dimension are
parameters.  In particular, the certificate contains finite entry lists, not a
dense vector of local data, and it has no pilot-row or auxiliary-place bound.

The retained coordinates are mapped into the actual ordinary presentation by
`retained`; the extended coordinates used for clearing the denominator are
related by `prime_matches`.  Neither map is required to be injective.  All
factorization hypotheses are on the actual entries of the finite scaled list.
-/

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.NonScalar

open K28NonScalar
open Elkies28.K28OrdinaryPresentation

local notation "K" => K28Cubic.K
local notation "O" => 𝓞 K

/-- A literal `FullData` row equipped with a complete scaled numerator
factorization certificate.  The dimensions `m` and `n` are arbitrary: `m`
indexes the sparse signed entries and `n` indexes the integral factor lists. -/
structure RowScaledCertificate {m n : ℕ}
    (v : Fin n → HeightOneSpectrum O)
    (f : Fin m → Fin n)
    (retained : Fin m → Fin 92638) where
  /-- The actual row of `FullData.A` certified by this structure. -/
  index : Fin 149155
  /-- The signed sparse entries before mapping to retained coordinates. -/
  entries : List (Fin m × ℤ)
  /-- Their representation in the extended coordinates. -/
  raw : List (Fin n × ℤ)
  /-- The integral denominator factor list. -/
  denominator : List (Fin n × ℕ)
  /-- The scaled-numerator factor list. -/
  scaled : List (Fin n × ℕ)
  /-- First parameter of the scaled integral numerator. -/
  a : ℤ
  /-- Second parameter of the scaled integral numerator. -/
  b : ℤ
  /-- Exact identification of the literal matrix row. -/
  A_row : FullData.A.row index =
    sparseRow (entries.map fun p => (retained p.1, p.2))
  /-- Authentication of the extended signed entries. -/
  raw_matches : raw = entries.map fun p => (f p.1, p.2)
  /-- Exact denominator-clearing arithmetic. -/
  merge : addPows raw (denominator.map fun p => (p.1, (p.2 : ℤ))) =
    scaled.map fun p => (p.1, (p.2 : ℤ))
  /-- Compatibility of the retained and extended actual place families. -/
  prime_matches : ordinaryPrime ∘ retained = v ∘ f
  /-- Complete factorization of the actual leading-coefficient denominator. -/
  denominator_factorization : integralPrimePowerProduct v denominator =
    Ideal.span {(K28Cubic.c1 : O)}
  /-- Distinctness only on places occurring in this row's scaled list. -/
  scaled_pairwise : scaled.Pairwise fun p q => v p.1 ≠ v q.1
  /-- A local prime-power divisibility certificate for every scaled entry. -/
  scaled_local : ∀ p ∈ scaled, (v p.1).asIdeal ^ p.2 ∣
    Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}
  /-- The product norm matches the norm of the scaled integral numerator. -/
  scaled_norm : (integralPrimePowerProduct v scaled).absNorm =
    (Algebra.norm ℤ (Elkies28.K28RowSixteen.scaledRaw a b)).natAbs

namespace RowScaledCertificate

variable {m n : ℕ}
variable {v : Fin n → HeightOneSpectrum O} {f : Fin m → Fin n}
variable {retained : Fin m → Fin 92638}

/-- Assemble pairwise distinctness, all local divisibility certificates, and
the single norm equality into the scaled principal-ideal factorization. -/
theorem scaledFactorization (c : RowScaledCertificate v f retained) :
    integralPrimePowerProduct v c.scaled =
      Ideal.span {Elkies28.K28RowSixteen.scaledRaw c.a c.b} := by
  have hnorm := c.scaled_norm
  rw [K28NonScalar.integralPrimePowerProduct_eq_primePowerProduct] at hnorm ⊢
  apply K28NonScalar.Factorization.primePowerProduct_eq_span_singleton
  · simpa only [List.pairwise_map, Function.comp_def] using c.scaled_pairwise
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact c.scaled_local q hq
  · exact hnorm

/-- The generic scaled-certificate endpoint: the actual literal matrix row is
an ordinary class relation.  This is the sparse-entry generalization of
`ClassRowFinal.ordinaryPi_A_row_eq_zero_of_scaled_and_c1`. -/
theorem ordinaryPi_A_row_eq_zero_of_scaled_and_c1
    (c : RowScaledCertificate v f retained) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row c.index) = 0 := by
  rw [c.A_row, ← K28NonScalar.ordinaryPi_eq_main]
  apply K28NonScalar.ordinaryPi_sparseRow_eq_zero_of_spanSingleton
    K ordinaryPrime _ (Elkies28.K28RawPrincipalRelations.rawElement c.a c.b)
  rw [K28NonScalar.primePowerProduct_map_index, c.prime_matches]
  apply K28NonScalar.rawPrimePowerProduct_eq_of_scaled_and_c1
    v f c.entries c.denominator c.scaled c.a c.b
  · rw [← c.raw_matches]
    exact c.merge
  · exact c.scaledFactorization
  · exact c.denominator_factorization

/-- Short method-style alias for the generic class-relation endpoint. -/
theorem ordinaryPi (c : RowScaledCertificate v f retained) :
    Elkies28.K28OrdinaryPresentation.ordinaryPi (FullData.A.row c.index) = 0 :=
  c.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

#print axioms Elkies28.NonScalar.RowScaledCertificate.scaledFactorization
#print axioms Elkies28.NonScalar.RowScaledCertificate.ordinaryPi_A_row_eq_zero_of_scaled_and_c1

end RowScaledCertificate
end Elkies28.NonScalar
