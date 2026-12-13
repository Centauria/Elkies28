import K28LocalizedRawRelations
import K28Audit.AxiomCheck

/-!
# Structural translation between root certificates and raw datums

This is a data-semantics bridge, not a family-wide raw-data lookup. It does not
identify the 17 special columns, prove `rawData` membership, or assert ordinary
modulo-square generation.  The latter still needs genuine list/prime transport.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28RootDatumAdapter

noncomputable section

open Elkies28.K28CompactRoot Elkies28.K28RootDatum
open Elkies28.K28ValuationAtoms Elkies28.K28PrimeThree

/-- Translate a compact root certificate into the ordinary root datum package.
The stored prime/exponent/root proofs are unchanged inputs; no global injectivity,
raw-list membership, or norm bound is assumed. -/
noncomputable def toDatum (c : RootCert) : Elkies28.K28RootDatum.Datum where
  rawColumn := c.original.val
  rationalPrime := c.p
  rawRoot := c.r.val
  translatedRoot := (c.t.cast : ℤ)
  prime := c.hp
  exponent := c.hpExp
  modelChange := by
    letI : Fact c.p.Prime := ⟨c.hp⟩
    letI : NeZero c.p := ⟨c.hp.ne_zero⟩
    simpa using c.hrt
  root := by
    calc
      Elkies28.K28GlobalPrime.hEval c.p ((c.t.cast : ℤ) : ZMod c.p) =
          Elkies28.K28RawSegment.hEval c.p c.t := by
        rw [ZMod.intCast_zmod_cast]
        rfl
      _ = 0 := c.ht
  leading := c.hc1


/-- Conversion back to a compact certificate preserves both finite roots and the
raw original position; the finite-residue casts use the supplied prime proof. -/
theorem certOfDatum_toDatum (c : RootCert) :
    certOfDatum (toDatum c) c.original.isLt = c := by
  letI : Fact c.p.Prime := ⟨c.hp⟩
  letI : NeZero c.p := ⟨c.hp.ne_zero⟩
  cases c with
  | mk original p hp r t hrt hc1 hpExp ht =>
    dsimp [toDatum, certOfDatum]
    congr 1 <;>
      simp [ZMod.natCast_zmod_val, Int.cast_natCast, ZMod.intCast_zmod_cast]

/-- Both constructions still denote the same genuine maximal-order prime.
This is not an inference from coincident rational-prime labels. -/
theorem primeOfCert_toDatum (c : RootCert) :
    primeOfCert c = (toDatum c).primeIdeal := by
  have h := primeOfCert_certOfDatum (toDatum c) c.original.isLt
  rw [certOfDatum_toDatum] at h
  exact h

/-- Raw position along this structural translation. -/
theorem toDatum_rawColumn (c : RootCert) :
    (toDatum c).rawColumn = c.original.val := rfl

assert_axioms_only certOfDatum_toDatum
assert_axioms_only primeOfCert_toDatum
assert_axioms_only toDatum_rawColumn

#print sig certOfDatum_toDatum
#print sig primeOfCert_toDatum
#print sig toDatum_rawColumn
#print axioms certOfDatum_toDatum
#print axioms primeOfCert_toDatum

end
end Elkies28.K28RootDatumAdapter
