import K28GeneralKummer
import K28RootDatum

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.K28Column

noncomputable section

open Elkies28.K28PrimeThree Elkies28.K28GlobalPrime Elkies28.K28RootDatum

/-- A raw factor-base column with its genuine maximal-order prime. -/
structure Column where
  rawColumn : ℕ
  rationalPrime : ℕ
  prime : HeightOneSpectrum (𝓞 K28Cubic.K)
  mem_primesOver : prime.asIdeal ∈
    (Ideal.span {(rationalPrime : ℤ)}).primesOver (𝓞 K28Cubic.K)

/-- Forget the proof fields to expose the actual ordinary class. -/
noncomputable def Column.ordinaryClass (c : Column) : Additive (ClassGroup (𝓞 K28Cubic.K)) :=
  Additive.ofMul c.prime.classGroupMk

/-- A root-labelled column as a raw column object. -/
noncomputable def ofDatum (d : Datum) : Column where
  rawColumn := d.rawColumn
  rationalPrime := d.rationalPrime
  prime := d.primeIdeal
  mem_primesOver := d.primeIdeal_mem

@[simp] theorem ofDatum_rawColumn (d : Datum) : (ofDatum d).rawColumn = d.rawColumn := rfl
@[simp] theorem ofDatum_rationalPrime (d : Datum) : (ofDatum d).rationalPrime = d.rationalPrime := rfl

/-- Construct a raw column from a genuine maximal-order point over the recorded prime. -/
noncomputable def ofPrime (raw p : ℕ) (v : HeightOneSpectrum (𝓞 K28Cubic.K))
    (hv : v.asIdeal ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K28Cubic.K)) : Column where
  rawColumn := raw
  rationalPrime := p
  prime := v
  mem_primesOver := hv

end
end Elkies28.K28Column
