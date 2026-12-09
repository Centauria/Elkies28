import NonScalar.ShardRowSupport

/-!
# Ordinary root certificates for retained columns 4899 and 4900

The large prime 48463 needs no separate local divisibility mechanism.  Its two
actual places are certified by the existing `RootCert` API, including the
ramified place.  This file supplies the arithmetic data, semantic equalities,
and the two representative row checks used by the ordinary shard path.
-/

open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid

namespace Elkies28.NonScalar.Large48463RootCert

noncomputable section

open Elkies28 Elkies28.K28PrimeThree Elkies28.K28Special
open Elkies28.K28RootDatum Elkies28.K28CompactRoot
open Elkies28.K28OrdinaryPresentation
open Elkies28.NonScalar.PrimeBridge Elkies28.NonScalar.ShardRowSupport
open Elkies28.K28RowSixteen

set_option maxRecDepth 1000000

theorem prime48463 : Nat.Prime 48463 := by norm_num

local instance : Fact (Nat.Prime 48463) := ⟨prime48463⟩

theorem exponent48463 :
    ¬(48463 : ℕ) ∣ NumberField.RingOfIntegers.exponent theta :=
  Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent

/-- Original/retained column 4899: raw root 34187 and translated root 5956. -/
def datum4899 : Datum where
  rawColumn := 4899
  rationalPrime := 48463
  rawRoot := 34187
  translatedRoot := 5956
  prime := prime48463
  exponent := exponent48463
  modelChange := by decide
  root := by decide
  leading := by decide

/-- Original/retained column 4900: raw root 20044 and translated root 36551. -/
def datum4900 : Datum where
  rawColumn := 4900
  rationalPrime := 48463
  rawRoot := 20044
  translatedRoot := 36551
  prime := prime48463
  exponent := exponent48463
  modelChange := by decide
  root := by decide
  leading := by decide

abbrev cert4899 : RootCert := certOfDatum datum4899 ⟨4899, by decide⟩
abbrev cert4900 : RootCert := certOfDatum datum4900 ⟨4900, by decide⟩

/-- The checked Datum prime is definitionally the raw column's global prime. -/
theorem datum4899_primeIdeal_eq_column4899 :
    datum4899.primeIdeal = K28Special.column4899.prime := by
  apply HeightOneSpectrum.ext
  change (Elkies28.K28GlobalPrime.primeOver 48463 5956
      datum4899.exponent datum4899.root).1 =
    (Elkies28.K28GlobalPrime.primeOver 48463 5956
      Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent (by decide)).1
  rfl

/-- The checked Datum prime is definitionally the raw column's global prime. -/
theorem datum4900_primeIdeal_eq_column4900 :
    datum4900.primeIdeal = K28Special.column4900.prime := by
  apply HeightOneSpectrum.ext
  change (Elkies28.K28GlobalPrime.primeOver 48463 36551
      datum4900.exponent datum4900.root).1 =
    (Elkies28.K28GlobalPrime.primeOver 48463 36551
      Elkies28.K28RepeatedRoots.Big48463.not_dvd_exponent (by decide)).1
  rfl

theorem cert4899_prime_eq_column4899 :
    primeOfCert cert4899 = K28Special.column4899.prime := by
  exact (datum_primeIdeal_eq_certOfDatum datum4899 ⟨4899, by decide⟩).symm.trans
    datum4899_primeIdeal_eq_column4899

theorem cert4900_prime_eq_column4900 :
    primeOfCert cert4900 = K28Special.column4900.prime := by
  exact (datum_primeIdeal_eq_certOfDatum datum4900 ⟨4900, by decide⟩).symm.trans
    datum4900_primeIdeal_eq_column4900

/-- The retained ordinary family reduces to the same raw column at 4899. -/
theorem ordinaryPrime4899_eq_cert :
    ordinaryPrime ⟨4899, by decide⟩ = primeOfCert cert4899 := by
  rw [← datum_primeIdeal_eq_certOfDatum datum4899 ⟨4899, by decide⟩]
  change K28Special.column4899.prime = datum4899.primeIdeal
  exact datum4899_primeIdeal_eq_column4899.symm

/-- The retained ordinary family reduces to the same raw column at 4900. -/
theorem ordinaryPrime4900_eq_cert :
    ordinaryPrime ⟨4900, by decide⟩ = primeOfCert cert4900 := by
  rw [← datum_primeIdeal_eq_certOfDatum datum4900 ⟨4900, by decide⟩]
  change K28Special.column4900.prime = datum4900.primeIdeal
  exact datum4900_primeIdeal_eq_column4900.symm

theorem extendedPrime4899_eq_cert :
    ClassRowFinal.extendedPrime ⟨4899, by decide⟩ = primeOfCert cert4899 :=
  (extendedPrime_eq_ordinaryPrime ⟨4899, by decide⟩ (by decide)).trans
    ordinaryPrime4899_eq_cert

theorem extendedPrime4900_eq_cert :
    ClassRowFinal.extendedPrime ⟨4900, by decide⟩ = primeOfCert cert4900 :=
  (extendedPrime_eq_ordinaryPrime ⟨4900, by decide⟩ (by decide)).trans
    ordinaryPrime4900_eq_cert

theorem ordinaryPrime4899_absNorm :
    (ordinaryPrime ⟨4899, by decide⟩).asIdeal.absNorm = 48463 := by
  rw [ordinaryPrime4899_eq_cert]
  exact primeOfCert_absNorm cert4899

theorem ordinaryPrime4900_absNorm :
    (ordinaryPrime ⟨4900, by decide⟩).asIdeal.absNorm = 48463 := by
  rw [ordinaryPrime4900_eq_cert]
  exact primeOfCert_absNorm cert4900

/-- The two translated roots are distinct even in `ZMod 48463`. -/
theorem cert4899_rootKey_ne_cert4900 : rootKey cert4899 ≠ rootKey cert4900 := by
  intro h
  have ht : cert4899.t = cert4900.t := by
    apply eq_of_heq
    cases h
  change (5956 : ZMod 48463) = (36551 : ZMod 48463) at ht
  exact (by decide : (5956 : ZMod 48463) ≠ (36551 : ZMod 48463)) ht

theorem cert4899_prime_ne_cert4900_prime : primeOfCert cert4899 ≠ primeOfCert cert4900 :=
  primeOfCert_ne_of_rootKey_ne cert4899 cert4900 cert4899_rootKey_ne_cert4900

def certificates : List RootCert := [cert4899, cert4900]

theorem certificates_pairwise_rootKey :
    certificates.Pairwise fun c d => rootKey c ≠ rootKey d := by
  apply List.Pairwise.cons
  · intro d hd
    simp only [List.mem_singleton] at hd
    subst d
    exact cert4899_rootKey_ne_cert4900
  · exact List.Pairwise.cons (by simp) List.Pairwise.nil

/-! ## Representative rows through the generic ordinary local path -/

def row554_a : ℤ := -14635413605416
def row554_b : ℤ := 5

def row4591_a : ℤ := -13612734288904
def row4591_b : ℤ := 1

theorem row554_scaledNorm : Algebra.norm ℤ (scaledRaw row554_a row554_b) =
    -4917418356603947204559867400173241114131535934281728827376299426273760215040000000 := by
  rw [RawArithmetic.norm_scaledRaw]
  norm_num [RawArithmetic.rawLinearNorm, row554_a, row554_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row4591_scaledNorm : Algebra.norm ℤ (scaledRaw row4591_a row4591_b) =
    -7994427212892595740424064826380753750652146408629632135667188106067656802304000000 := by
  rw [RawArithmetic.norm_scaledRaw]
  norm_num [RawArithmetic.rawLinearNorm, row4591_a, row4591_b,
    K28Cubic.c1, K28Cubic.k, K28Cubic.cubA, K28Cubic.cubC]

theorem row554_extendedPrime_pow :
    (ClassRowFinal.extendedPrime ⟨4899, by decide⟩).asIdeal ^ 1 ∣
      Ideal.span {scaledRaw row554_a row554_b} := by
  apply extendedPrime_pow_dvd_span_of_cert row554_a row554_b
    ⟨4899, by decide⟩ cert4899 extendedPrime4899_eq_cert
    (Or.inl (by norm_num [row554_a])) (e := 1)
  · change ¬(48463 : ℤ) ∣ row554_b
    norm_num [row554_b]
  · change (row554_a : ZMod 48463) + (row554_b : ZMod 48463) *
      (34187 : ZMod 48463) = 0
    norm_num [row554_a, row554_b]
    decide +kernel
  · rw [row554_scaledNorm]
    norm_num [cert4899, certOfDatum, datum4899]
  · rw [row554_scaledNorm]
    norm_num [cert4899, certOfDatum, datum4899]

theorem row4591_extendedPrime_pow :
    (ClassRowFinal.extendedPrime ⟨4900, by decide⟩).asIdeal ^ 1 ∣
      Ideal.span {scaledRaw row4591_a row4591_b} := by
  apply extendedPrime_pow_dvd_span_of_cert row4591_a row4591_b
    ⟨4900, by decide⟩ cert4900 extendedPrime4900_eq_cert
    (Or.inl (by norm_num [row4591_a])) (e := 1)
  · change ¬(48463 : ℤ) ∣ row4591_b
    norm_num [row4591_b]
  · change (row4591_a : ZMod 48463) + (row4591_b : ZMod 48463) *
      (20044 : ZMod 48463) = 0
    norm_num [row4591_a, row4591_b]
    decide +kernel
  · rw [row4591_scaledNorm]
    norm_num [cert4900, certOfDatum, datum4900]
  · rw [row4591_scaledNorm]
    norm_num [cert4900, certOfDatum, datum4900]

/-- The ordinary-path divisibility is literally at raw column 4899. -/
theorem row554_column4899_pow : K28Special.column4899.prime.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row554_a row554_b} := by
  rw [← cert4899_prime_eq_column4899, ← extendedPrime4899_eq_cert]
  exact row554_extendedPrime_pow

/-- The ordinary-path divisibility is literally at raw column 4900. -/
theorem row4591_column4900_pow : K28Special.column4900.prime.asIdeal ^ 1 ∣
    Ideal.span {scaledRaw row4591_a row4591_b} := by
  rw [← cert4900_prime_eq_column4900, ← extendedPrime4900_eq_cert]
  exact row4591_extendedPrime_pow

end
end Elkies28.NonScalar.Large48463RootCert
