import K28CompactRoot
import K28RootDatum

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.PrimeBridge

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime
open Elkies28.K28RootDatum Elkies28.K28CompactRoot

/-- The integer-lift and `ZMod`-root Kummer constructors denote the same prime. -/
theorem datum_primeIdeal_eq_primeOfRoot (d : Datum) [Fact d.rationalPrime.Prime] :
    d.primeIdeal = primeOfRoot d.rationalPrime
      (d.translatedRoot : ZMod d.rationalPrime) d.exponent d.root := by
  apply HeightOneSpectrum.ext
  change (primeOver d.rationalPrime d.translatedRoot d.exponent d.root).1 =
    (primeOverOfRoot d.rationalPrime (d.translatedRoot : ZMod d.rationalPrime)
      d.exponent d.root).1
  unfold primeOver primeOverOfRoot
  have hfactor :
      (⟨(linearLift d.translatedRoot).map (Int.castRingHom (ZMod d.rationalPrime)),
        linearLift_mem d.rationalPrime d.translatedRoot d.root⟩ :
        RingOfIntegers.monicFactorsMod theta d.rationalPrime) =
      ⟨X - C (d.translatedRoot : ZMod d.rationalPrime),
        linear_mem_monicFactorsMod d.rationalPrime
          (d.translatedRoot : ZMod d.rationalPrime) d.root⟩ := by
    apply Subtype.ext
    exact linearLift_map d.rationalPrime d.translatedRoot
  rw [hfactor]

/-- Package an existing audited Datum as a generic root certificate. -/
def certOfDatum (d : Datum) (original : Fin 92945) : RootCert where
  original := original
  p := d.rationalPrime
  hp := d.prime
  r := (d.rawRoot : ZMod d.rationalPrime)
  t := (d.translatedRoot : ZMod d.rationalPrime)
  hrt := d.modelChange
  hc1 := d.leading
  hpExp := d.exponent
  ht := d.root

/-- The generic valuation theorem therefore applies to the actual Datum prime. -/
theorem datum_primeIdeal_eq_certOfDatum (d : Datum) (original : Fin 92945) :
    d.primeIdeal = primeOfCert (certOfDatum d original) := by
  letI : Fact d.rationalPrime.Prime := ⟨d.prime⟩
  exact datum_primeIdeal_eq_primeOfRoot d

/-- A generated certificate is accepted when its data equal the audited Datum. -/
theorem datum_primeIdeal_eq_primeOfCert_of_eq (d : Datum) (c : RootCert)
    (hc : c = certOfDatum d c.original) :
    d.primeIdeal = primeOfCert c := by
  rw [hc]
  exact datum_primeIdeal_eq_certOfDatum d c.original

end
end Elkies28.NonScalar.PrimeBridge
