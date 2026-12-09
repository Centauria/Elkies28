import NonScalar.RowScaledCertificate
import NonScalar.SmallPlaceDistinct
import NonScalar.Special23Local
import NonScalar.FiveAllLocal
import NonScalar.RamifiedScaledLocal
import NonScalar.QuadraticScaledLocal
import RawKummer
import NonScalar.PrimeBridge
import NonScalar.PrimeDistinct

/-!
# Generic support for generated non-scalar row shards

The finite pairwise argument uses only ordinary positions occurring in the
current row and their actual `RootCert`s.  No pilot occurrence list, global
injectivity claim, or dense vector of local data is used.  The local wrappers
below are for arbitrary integral `a,b`; generated rows supply only literal
arithmetic certificates.
-/

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.NonScalar.ShardRowSupport

open Elkies28 Elkies28.K28CompactRoot Elkies28.K28OrdinaryPresentation
open Elkies28.NonScalar.ClassRowFinal
open Elkies28.NonScalar.SmallPlaceDistinct
open Elkies28.NonScalar.PrimeDistinct
open Elkies28.K28RowSixteen

noncomputable section

set_option maxRecDepth 1000000

/-- The retained branch of the actual extended family. -/
theorem extendedPrime_eq_ordinaryPrime (i : Fin 92641) (hi : i.val < 92638) :
    extendedPrime i = ordinaryPrime ⟨i.val, hi⟩ := by
  simp [ClassRowFinal.extendedPrime, hi]

/-- The first fifteen coordinates are exactly the bounded small-place family. -/
theorem extendedPrime_eq_smallPlace {i : Fin 92641} (hi : i.val < 15) :
    extendedPrime i = smallPlace ⟨i.val, hi⟩ := by
  change extendedPrime (Fin.castAdd 92626 ⟨i.val, hi⟩) = smallPlace ⟨i.val, hi⟩
  generalize (⟨i.val, hi⟩ : Fin 15) = j
  fin_cases j <;>
    simp [ClassRowFinal.extendedPrime, SmallPlaceDistinct.smallPlace]

/-- The last three coordinates are exactly the auxiliary quadratic family. -/
theorem extendedPrime_eq_auxiliaryPlace {i : Fin 92641} (hi : 92638 ≤ i.val) :
    extendedPrime i = auxiliaryPlace ⟨i.val - 92638, by omega⟩ := by
  simp [ClassRowFinal.extendedPrime, SmallPlaceDistinct.auxiliaryPlace,
    Nat.not_lt.mpr hi]

/-- A translated root and its rational prime form a dependent numeric key. -/
def rootKey (c : RootCert) : Σ p : ℕ, ZMod p := ⟨c.p, c.t⟩

/-- Distinct actual translated-root keys give distinct certified primes. -/
theorem primeOfCert_ne_of_rootKey_ne (c d : RootCert) (h : rootKey c ≠ rootKey d) :
    Elkies28.K28CompactRoot.primeOfCert c ≠
      Elkies28.K28CompactRoot.primeOfCert d := by
  open Elkies28.NonScalar.PrimeBridge in
    by_cases hp : c.p = d.p
    · cases d with
      | mk original p hprime raw translated hrt hc1 hexp hroot =>
        cases hp
        letI : Fact c.p.Prime := ⟨c.hp⟩
        change primeOfRoot c.p c.t c.hpExp c.ht ≠
          primeOfRoot c.p translated hexp hroot
        apply primeOfRoot_ne_of_root_ne
        intro heq
        apply h
        exact Sigma.ext rfl (heq_of_eq heq)
    · exact primeOfCert_ne_of_p_ne c d hp

/-- Pairwise key distinctness maps to pairwise prime distinctness. -/
theorem pairwise_primeOfCert_of_pairwise_rootKey (cs : List RootCert)
    (h : cs.Pairwise fun c d => rootKey c ≠ rootKey d) :
    (cs.map Elkies28.K28CompactRoot.primeOfCert).Pairwise (· ≠ ·) := by
  induction cs with
  | nil => simp only [List.map_nil]; exact List.Pairwise.nil
  | cons c cs ih =>
    simp only [List.pairwise_cons] at h
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih h.2⟩
    intro hd hmem
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hmem
    exact primeOfCert_ne_of_rootKey_ne c d (h.1 d hd)

/-- Ordinary membership in a row's generated finite position list. -/
theorem exists_extendedPrime_ordinary_of_mem {positions : List (Fin 92638)}
    {i : Fin 92641} (hi : i.val ∈ positions.map Fin.val) :
    ∃ j, j ∈ positions ∧ i = Fin.castAdd 3 j ∧ extendedPrime i = ordinaryPrime j := by
  obtain ⟨j, hj, hji⟩ := List.mem_map.mp hi
  have hcast : i = Fin.castAdd 3 j := Fin.ext hji.symm
  refine ⟨j, hj, hcast, ?_⟩
  rw [hcast]
  exact ClassRowFinal.extendedPrime_castAdd j

/-- Recover the actual root certificate attached to an occurring position. -/
theorem ordinary_cert_of_mem {positions : List (Fin 92638)}
    {certificates : List RootCert}
    (hmap : positions.map ordinaryPrime =
      certificates.map Elkies28.K28CompactRoot.primeOfCert)
    {j : Fin 92638} (hj : j ∈ positions) :
    ∃ c, c ∈ certificates ∧ ordinaryPrime j =
      Elkies28.K28CompactRoot.primeOfCert c := by
  have hm : ordinaryPrime j ∈ positions.map ordinaryPrime :=
    List.mem_map.mpr ⟨j, hj, rfl⟩
  rw [hmap] at hm
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
  exact ⟨c, hc, hce.symm⟩

/-- Pairwise distinctness on an arbitrary sorted row support. -/
theorem pairwise_extendedPrime_of_sorted
    (xs : List (Fin 92641 × ℕ))
    (positions : List (Fin 92638)) (certificates : List RootCert)
    (hsorted : xs.Pairwise fun a b => a.1 < b.1)
    (hcoverage : ∀ p ∈ xs, p.1.val < 15 ∨ 92638 ≤ p.1.val ∨
      p.1.val ∈ positions.map Fin.val)
    (hnodup : positions.Nodup)
    (hmap : positions.map ordinaryPrime =
      certificates.map Elkies28.K28CompactRoot.primeOfCert)
    (hkeys : certificates.Pairwise fun c d => rootKey c ≠ rootKey d)
    (hp : ∀ c ∈ certificates, 29 ≤ c.p) :
    xs.Pairwise fun a b => extendedPrime a.1 ≠ extendedPrime b.1 := by
  have hvalues : (positions.map ordinaryPrime).Nodup := by
    rw [hmap]
    exact pairwise_primeOfCert_of_pairwise_rootKey certificates hkeys
  have hinj := (List.nodup_map_iff_inj_on hnodup).mp hvalues
  refine hsorted.imp_of_mem ?_
  intro a b ha hb hab
  have habne : a.1 ≠ b.1 := ne_of_lt hab
  rcases hcoverage a ha with haS | haRest
  · rcases hcoverage b hb with hbS | hbRest
    · rw [extendedPrime_eq_smallPlace haS, extendedPrime_eq_smallPlace hbS]
      apply smallPlace_pairwise_ne
      intro h
      exact habne (Fin.ext (congrArg (fun j : Fin 15 => j.val) h))
    · rcases hbRest with hbA | hbO
      · rw [extendedPrime_eq_smallPlace haS, extendedPrime_eq_auxiliaryPlace hbA]
        exact smallPlace_ne_auxiliaryPlace _ _
      · obtain ⟨j, hj, _, hja⟩ := exists_extendedPrime_ordinary_of_mem hbO
        obtain ⟨c, hc, hce⟩ := ordinary_cert_of_mem hmap hj
        rw [extendedPrime_eq_smallPlace haS, hja]
        exact (ordinaryPrime_ne_smallPlace_of_cert j c hce _ (hp c hc)).symm
  · rcases haRest with haA | haO
    · rcases hcoverage b hb with hbS | hbRest
      · rw [extendedPrime_eq_auxiliaryPlace haA, extendedPrime_eq_smallPlace hbS]
        exact (smallPlace_ne_auxiliaryPlace _ _).symm
      · rcases hbRest with hbA | hbO
        · rw [extendedPrime_eq_auxiliaryPlace haA, extendedPrime_eq_auxiliaryPlace hbA]
          apply auxiliaryPlace_pairwise_ne
          intro h
          apply habne
          apply Fin.ext
          have hval := congrArg (fun j : Fin 3 => j.val) h
          dsimp only at hval
          omega
        · obtain ⟨j, hj, _, hja⟩ := exists_extendedPrime_ordinary_of_mem hbO
          obtain ⟨c, hc, hce⟩ := ordinary_cert_of_mem hmap hj
          rw [extendedPrime_eq_auxiliaryPlace haA, hja]
          exact (ordinaryPrime_ne_auxiliaryPlace_of_cert j c hce _ (hp c hc)).symm
    · rcases hcoverage b hb with hbS | hbRest
      · obtain ⟨j, hj, _, hja⟩ := exists_extendedPrime_ordinary_of_mem haO
        obtain ⟨c, hc, hce⟩ := ordinary_cert_of_mem hmap hj
        rw [hja, extendedPrime_eq_smallPlace hbS]
        exact ordinaryPrime_ne_smallPlace_of_cert j c hce _ (hp c hc)
      · rcases hbRest with hbA | hbO
        · obtain ⟨j, hj, _, hja⟩ := exists_extendedPrime_ordinary_of_mem haO
          obtain ⟨c, hc, hce⟩ := ordinary_cert_of_mem hmap hj
          rw [hja, extendedPrime_eq_auxiliaryPlace hbA]
          exact ordinaryPrime_ne_auxiliaryPlace_of_cert j c hce _ (hp c hc)
        · obtain ⟨j, hj, hai, hja⟩ := exists_extendedPrime_ordinary_of_mem haO
          obtain ⟨k, hk, hbi, hkb⟩ := exists_extendedPrime_ordinary_of_mem hbO
          rw [hja, hkb]
          intro heq
          have hjk : j = k := hinj j hj k hk heq
          apply habne
          exact hai.trans ((congrArg (Fin.castAdd 3) hjk).trans hbi.symm)

/-- Norm of an arbitrary finite integral prime-power product. -/
theorem absNorm_integralPrimePowerProduct
    (v : Fin 92641 → HeightOneSpectrum (𝓞 K28Cubic.K))
    (xs : List (Fin 92641 × ℕ)) :
    (K28NonScalar.integralPrimePowerProduct v xs).absNorm =
      (xs.map fun x => (v x.1).asIdeal.absNorm ^ x.2).prod := by
  rw [K28NonScalar.integralPrimePowerProduct_eq_primePowerProduct]
  rw [K28NonScalar.Factorization.absNorm_primePowerProduct]
  simp only [List.map_map, Function.comp_def]

/-- Absolute norm on any of the first fifteen extended coordinates. -/
theorem extendedPrime_absNorm_of_small {i : Fin 92641} (hi : i.val < 15) :
    (extendedPrime i).asIdeal.absNorm =
      smallRationalPrime ⟨i.val, hi⟩ := by
  rw [extendedPrime_eq_smallPlace hi, smallPlace_absNorm,
    smallColumn_rationalPrime]

@[simp] theorem extendedPrime_absNorm_92638 :
    (extendedPrime ⟨92638, by decide⟩).asIdeal.absNorm = 49 := by
  rw [ClassRowFinal.extendedPrime_aux_92638]
  exact PilotPrimeSemantics.auxiliary_seven_absNorm

@[simp] theorem extendedPrime_absNorm_92639 :
    (extendedPrime ⟨92639, by decide⟩).asIdeal.absNorm = 121 := by
  rw [ClassRowFinal.extendedPrime_aux_92639]
  exact PilotPrimeSemantics.auxiliary_eleven_absNorm

@[simp] theorem extendedPrime_absNorm_92640 :
    (extendedPrime ⟨92640, by decide⟩).asIdeal.absNorm = 169 := by
  rw [ClassRowFinal.extendedPrime_aux_92640]
  exact PilotPrimeSemantics.auxiliary_thirteen_absNorm

/-- Generic exact-root local power, including higher-order ordinary places. -/
theorem extendedPrime_pow_dvd_span_of_cert
    (a b : ℤ) (j : Fin 92641) (cert : RootCert)
    (hprime : extendedPrime j = Elkies28.K28CompactRoot.primeOfCert cert)
    (hab : a ≠ 0 ∨ b ≠ 0) (hb : ¬(cert.p : ℤ) ∣ b)
    (hr : (a : ZMod cert.p) + (b : ZMod cert.p) * cert.r = 0)
    (e : ℕ)
    (he : cert.p ^ e ∣ (Algebra.norm ℤ (scaledRaw a b)).natAbs)
    (he1 : ¬cert.p ^ (e + 1) ∣ (Algebra.norm ℤ (scaledRaw a b)).natAbs) :
    (extendedPrime j).asIdeal ^ e ∣ Ideal.span {scaledRaw a b} := by
  have hm := Elkies28.K28RawKummer.multiplicity_scaledRaw_primeOfCert
    a b hab cert hb hr e he he1
  rw [hprime, ← hm]
  exact pow_multiplicity_dvd _ _

/-- Exact dyadic simple-prime wrapper at retained column one. -/
theorem twoSecond_pow_dvd_span (a b : ℤ)
    (c : Special23Local.DyadicCertificate a b) :
    (extendedPrime ⟨1, by decide⟩).asIdeal ^ c.e ∣
      Ideal.span {scaledRaw a b} := by
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00001]
  exact Ideal.dvd_span_singleton.mpr
    (Special23Local.scaledRaw_dyadic_exact a b c).1

/-- Exact shifted dyadic wrapper at retained column zero. -/
theorem twoFirst_pow_dvd_span (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0)
    (c : Special23Local.DyadicCertificate a b) (j : ℕ)
    (hN : 2 ^ (c.e + 20 + j) ∣ (Ideal.span {scaledRaw a b}).absNorm)
    (hN1 : ¬2 ^ (c.e + 20 + j + 1) ∣ (Ideal.span {scaledRaw a b}).absNorm) :
    (extendedPrime ⟨0, by decide⟩).asIdeal ^ (20 + j) ∣
      Ideal.span {scaledRaw a b} := by
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00000]
  exact Ideal.dvd_span_singleton.mpr
    (Special23Local.scaledRaw_thetaAddOne_exact a b hab c j hN hN1).1

/-- Exact ramified-seventeen wrapper at retained column eleven. -/
theorem seventeenRamified_pow_dvd_span (a b : ℤ)
    (c : RamifiedScaledLocal.RamifiedNormCertificate)
    (valid : c.ValidAt 17 a b 4) :
    (extendedPrime ⟨11, by decide⟩).asIdeal ^ c.e ∣
      Ideal.span {scaledRaw a b} := by
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00011]
  exact Ideal.dvd_span_singleton.mpr
    (RamifiedScaledLocal.seventeen_exact a b c valid).1

/-- Exact ramified-nineteen wrapper at retained column fourteen. -/
theorem nineteenRamified_pow_dvd_span (a b : ℤ)
    (c : RamifiedScaledLocal.RamifiedNormCertificate)
    (valid : c.ValidAt 19 a b 18) :
    (extendedPrime ⟨14, by decide⟩).asIdeal ^ c.e ∣
      Ideal.span {scaledRaw a b} := by
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00014]
  exact Ideal.dvd_span_singleton.mpr
    (RamifiedScaledLocal.nineteen_exact a b c valid).1

/-- The common denominator, without importing any generated row module. -/
def shardDenominatorList : List (Fin 92641 × ℕ) := [
  (⟨0, by decide⟩, 20), (⟨1, by decide⟩, 10), (⟨5, by decide⟩, 3),
  (⟨6, by decide⟩, 3), (⟨7, by decide⟩, 3), (⟨8, by decide⟩, 2),
  (⟨9, by decide⟩, 1), (⟨10, by decide⟩, 2), (⟨11, by decide⟩, 4),
  (⟨12, by decide⟩, 2), (⟨13, by decide⟩, 1), (⟨14, by decide⟩, 2),
  (⟨92638, by decide⟩, 2), (⟨92639, by decide⟩, 1), (⟨92640, by decide⟩, 2)
]

private theorem seven_vOne_eq_column008 :
    Elkies28.K28SmallResidueTwo.Seven.vOne = Elkies28.K28Special.column008.prime := by
  apply HeightOneSpectrum.ext
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact Elkies28.K28SmallResidueTwo.Seven.vOne_eq_span.trans
    (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28PrimeSeven.eta 7
      (Elkies28.K28Special.Qadd 4)
      Elkies28.K28PrimeSeven.not_seven_dvd_exponent_eta
      Elkies28.K28Special.Seven.mem4).symm

private theorem eleven_vOne_eq_column009 :
    Elkies28.K28SmallResidueTwo.Eleven.vOne = Elkies28.K28Special.column009.prime := by
  apply HeightOneSpectrum.ext
  letI : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact Elkies28.K28SmallResidueTwo.Eleven.vOne_eq_span.trans
    (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28EtaGenerator.eta 11
      (Elkies28.K28Special.Qadd 3)
      Elkies28.K28PrimeElevenThirteen.Eleven.not_dvd_exponent
      Elkies28.K28Special.Eleven.mem3).symm

private theorem thirteen_vOne_eq_column010 :
    Elkies28.K28SmallResidueTwo.Thirteen.vOne = Elkies28.K28Special.column010.prime := by
  apply HeightOneSpectrum.ext
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact Elkies28.K28SmallResidueTwo.Thirteen.vOne_eq_span.trans
    (Elkies28.GeneralKummer.primeQ_eq_span Elkies28.K28EtaGenerator.eta 13
      (Elkies28.K28Special.Qadd 9)
      Elkies28.K28PrimeElevenThirteen.Thirteen.not_dvd_exponent
      Elkies28.K28Special.Thirteen.mem9).symm

/-- Exact factorization of the common scalar-clearing denominator. -/
theorem shardDenominator_factorization :
    K28NonScalar.integralPrimePowerProduct extendedPrime shardDenominatorList =
      Ideal.span {(K28Cubic.c1 : 𝓞 K28Cubic.K)} := by
  simp only [K28NonScalar.integralPrimePowerProduct,
    shardDenominatorList, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00000]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00001]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00005]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00006]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00007]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00008]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00009]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00010]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00011]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00012]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00013]
  rw [extendedPrime_eq_ordinaryPrime _ (by decide),
    GeneratedLookup.SpecialRows.ordinaryPrime_00014]
  simp only [Elkies28.K28Special.column000, Elkies28.K28Special.column001,
    Elkies28.K28Column.ofPrime, Elkies28.K28Special.Two.thetaAddOnePrime,
    Elkies28.K28DyadicRelation.dyadicThetaPrime]
  rw [← seven_vOne_eq_column008, ← eleven_vOne_eq_column009,
    ← thirteen_vOne_eq_column010,
    ClassRowFinal.extendedPrime_aux_92638,
    ClassRowFinal.extendedPrime_aux_92639, ClassRowFinal.extendedPrime_aux_92640,
    Elkies28.NonScalar.span_c1_factorization]
  ring

/-- Package one literal row without any row-bound or pilot-list premise. -/
def mkExtendedRowCertificate
    (index : Fin 149155)
    (entries : List (Fin 92638 × ℤ))
    (raw : List (Fin 92641 × ℤ))
    (denominator scaled : List (Fin 92641 × ℕ))
    (a b : ℤ)
    (hA : FullData.A.row index = K28NonScalar.sparseRow entries)
    (hraw : raw = entries.map fun p => (Fin.castAdd 3 p.1, p.2))
    (hmerge : K28NonScalar.addPows raw
      (denominator.map fun p => (p.1, (p.2 : ℤ))) =
        scaled.map fun p => (p.1, (p.2 : ℤ)))
    (hden : K28NonScalar.integralPrimePowerProduct extendedPrime denominator =
      Ideal.span {(K28Cubic.c1 : 𝓞 K28Cubic.K)})
    (hscaled : scaled.Pairwise fun p q => extendedPrime p.1 ≠ extendedPrime q.1)
    (hlocal : ∀ p ∈ scaled, (extendedPrime p.1).asIdeal ^ p.2 ∣
      Ideal.span {scaledRaw a b})
    (hnorm : (K28NonScalar.integralPrimePowerProduct extendedPrime scaled).absNorm =
      (Algebra.norm ℤ (scaledRaw a b)).natAbs) :
    RowScaledCertificate extendedPrime (Fin.castAdd 3) id where
  index := index
  entries := entries
  raw := raw
  denominator := denominator
  scaled := scaled
  a := a
  b := b
  A_row := by simpa using hA
  raw_matches := hraw
  merge := hmerge
  prime_matches := by
    funext j
    simpa only [Function.comp_apply, id_eq] using (extendedPrime_castAdd j).symm
  denominator_factorization := hden
  scaled_pairwise := hscaled
  scaled_local := hlocal
  scaled_norm := hnorm

end
end Elkies28.NonScalar.ShardRowSupport
