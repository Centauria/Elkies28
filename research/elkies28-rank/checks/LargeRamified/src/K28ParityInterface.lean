import K28KummerWitness
import K28LocalizedEvenValuationSquare

/-!
# Exact K28 target exposed by the parity certificate

`k28_product_localized_square_of_even_counts` is conditional: the hypothesis
`h` is the remaining data theorem, not an asserted fact.  It records precisely
what the generated valuation certificate must prove for the recovered support.
-/

open scoped nonZeroDivisors
open IsDedekindDomain
open NumberField

namespace Elkies28.K28KummerWitness

noncomputable section

/-- The nonzero recovered product, packaged as a unit of the ambient field. -/
def productUnit (data : List (ℚ × ℕ)) : K28Cubic.Kˣ :=
  Units.mk0 (product data) (product_ne_zero data)

/-- The ideal-level consequence of proving even valuations outside `S` for an
explicit recovered K28 relation product. -/
theorem k28_product_localized_square_of_even_counts
    (S : Set (HeightOneSpectrum (𝓞 K28Cubic.K))) (data : List (ℚ × ℕ))
    (h : ∀ v : HeightOneSpectrum (𝓞 K28Cubic.K), v ∉ S →
      Even (FractionalIdeal.count K28Cubic.K v
        (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (product data)))) :
    ∃ J : (FractionalIdeal (S.integer K28Cubic.K)⁰ K28Cubic.K)ˣ,
      toPrincipalIdeal (S.integer K28Cubic.K) K28Cubic.K (productUnit data) = J ^ 2 := by
  apply ParityCertificate.localized_principal_ideal_square_of_even_count
    K28Cubic.K S (productUnit data)
  intro v hv
  change Even (FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰ (product data)))
  exact h v hv

#print axioms Elkies28.K28KummerWitness.k28_product_localized_square_of_even_counts

end

end Elkies28.K28KummerWitness
