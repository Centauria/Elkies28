import K28LocalizedSparseRow
import K28Audit.AxiomCheck

/-! # Finite decoded support for localized sparse rows

`PackedCSR.lookup` is zero outside the decoded entry list.  Consequently a
nonzero raw coefficient supplies an actual entry, not a case split on all 92945
indices.  The certificates below separate those entries into selected retained
coordinates and explicit small-rational raw fibres.  All selected-prime and
ordinary principal-valuation hypotheses of the parent theorem remain intact.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 1000000
set_option Elab.async false

open Polynomial NumberField IsDedekindDomain
open scoped nonZeroDivisors

namespace Elkies28.K28LocalizedFiniteSparseSupport
noncomputable section
open scoped Classical

open Elkies28.PackedCSR Elkies28.K28OrdinaryPresentation
open Elkies28.K28LocalizedMod2Characters
open Elkies28.K28LocalizedSparseRow Elkies28.K28RootDatum
open Elkies28.K28RawPrincipalRelations Elkies28.K28NormParity

/-- A raw prime lying over one of the nine genuinely small rational primes. -/
def SmallRawCoordinate (c : Fin 92945) : Prop :=
  ∃ p : ℕ, p.Prime ∧ below (rawPrime c) = p ∧ SmallNine p

/-- Every nonzero first-match CSR lookup has an entry at that column. -/
theorem mem_of_lookup_ne_zero {es : List Entry} {c : ℕ}
    (hc : lookup es c ≠ 0) : ∃ e ∈ es, e.1 = c := by
  by_cases hmem : c ∈ es.map Prod.fst
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
    exact ⟨e, he, rfl⟩
  · exact (hc (lookup_eq_zero_of_notMem hmem)).elim

/-- Turn a decoded-entry support partition into the actual raw small-prime
certificate. `hbound` and `hrawsupport` concern only the explicit list `es`.
No equality of general raw and retained indices is asserted. -/
theorem smallRawCoordinate_of_finite_support {ι κ : Type*}
    (es : List Entry) (retained : ι → Fin 92638)
    (bad : κ → Fin 92945) (badPrime : κ → ℕ)
    (hbad : ∀ j, (badPrime j).Prime ∧
      below (rawPrime (bad j)) = badPrime j ∧ SmallNine (badPrime j))
    (hbound : ∀ e ∈ es, e.1 < 92945)
    (hrawsupport : ∀ e ∈ es,
      (∃ j, e.1 = (FullData.keep (retained j)).val) ∨
        (∃ j, e.1 = (bad j).val))
    (c : Fin 92945) (hc : lookup es c.val ≠ 0)
    (hout : c ∉ Set.range (fun j => FullData.keep (retained j))) :
    SmallRawCoordinate c := by
  obtain ⟨e, he, hcol⟩ := mem_of_lookup_ne_zero hc
  have hboundE := hbound e he
  have hcE : c = (⟨e.1, hboundE⟩ : Fin 92945) := Fin.ext hcol.symm
  subst c
  rcases hrawsupport e he with hselected | hsmall
  · exact (hout (by
      obtain ⟨j, hj⟩ := hselected
      exact ⟨j, Fin.ext hj.symm⟩)).elim
  · obtain ⟨j, hj⟩ := hsmall
    have hcj : (⟨e.1, hboundE⟩ : Fin 92945) = bad j := Fin.ext hj
    exact ⟨badPrime j, (hbad j).1, by simpa only [hcj] using (hbad j).2.1,
      (hbad j).2.2⟩

/-- The parent localized-row theorem with the nonzero raw support supplied as
an explicit finite list partition. No whole-raw-space decidability calculation,
ordinary integer relation, or generation hypothesis is introduced. -/
theorem Amod_mulVec_characterEvaluation_of_finite_bad_support
    {ι κ : Type*} [Fintype ι]
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) (N : ℕ)
    (habsNorm : (Ideal.span {Elkies28.K28RowSixteen.scaledRaw a b}).absNorm = N)
    (datum : ι → Datum) (retained : ι → Fin 92638)
    (hprime : ∀ j, ordinaryPrime (retained j) = (datum j).primeIdeal)
    (hinj : Function.Injective (fun j => ordinaryPrime (retained j)))
    (hmem : ∀ j, Elkies28.K28RowSixteen.scaledRaw a b ∈ (datum j).primeIdeal.asIdeal)
    (hb : ∀ j, ¬((datum j).rationalPrime : ℤ) ∣ b)
    (hcover : ∀ {p : ℕ}, p.Prime → p ∣ N →
      SmallNine p ∨ ∃ j, p = (datum j).rationalPrime)
    (i : Fin 149155) (es : List Entry)
    (hdecode : decode 131072 32 (FullData.rowCode i.val) = es)
    (hselected_coeff : ∀ j, lookup es (FullData.keep (retained j)).val =
      rawPrincipalExponents a b hab (datum j).primeIdeal)
    (bad : κ → Fin 92945) (badPrime : κ → ℕ)
    (hbad : ∀ j, (badPrime j).Prime ∧
      below (rawPrime (bad j)) = badPrime j ∧ SmallNine (badPrime j))
    (hbound : ∀ e ∈ es, e.1 < 92945)
    (hrawsupport : ∀ e ∈ es,
      (∃ j, e.1 = (FullData.keep (retained j)).val) ∨
        (∃ j, e.1 = (bad j).val)) :
    ∀ χ : Character, Elkies28.K28TwoLocal.Amod.mulVec (characterEvaluation χ) i = 0 :=
  Amod_mulVec_characterEvaluation_of_decoded_sparse_row
    a b hab N habsNorm datum retained hprime hinj hmem hb hcover i es hdecode
    hselected_coeff (smallRawCoordinate_of_finite_support es retained bad badPrime
      hbad hbound hrawsupport)

#print sig mem_of_lookup_ne_zero
#print sig smallRawCoordinate_of_finite_support
#print sig Amod_mulVec_characterEvaluation_of_finite_bad_support

assert_axioms_only mem_of_lookup_ne_zero
assert_axioms_only smallRawCoordinate_of_finite_support
assert_axioms_only Amod_mulVec_characterEvaluation_of_finite_bad_support

end
end Elkies28.K28LocalizedFiniteSparseSupport
