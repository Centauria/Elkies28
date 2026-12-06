import K28Small48463Simple
import OddAggregateSquare

open Polynomial NumberField IsDedekindDomain
open Elkies28.K28HenselBridge Elkies28.K28KummerWitnessData

namespace Elkies28.K28Small48463.Simple.Prime48463Root36551

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

abbrev R := 𝓞 K28Cubic.K

local notation "z" => algebraMap ℤ R

local instance : Fact (Nat.Prime 48463) := ⟨by norm_num⟩

local instance : v.asIdeal.LiesOver (Ideal.span {((48463 : ℕ) : ℤ)}) := by
  let P := (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod exponent_not_dvd).symm
    ⟨q.map (Int.castRingHom (ZMod 48463)), q_mem⟩
  change P.1.LiesOver _
  exact P.2.2

/-- The Hensel lift of the simple root to precision two. -/
def liftRoot : ℤ := 2265827190

private theorem theta_sub_lift_mem :
    K28PrimeThree.theta - z liftRoot ∈ v.asIdeal ^ 2 := by
  apply k28_theta_sub_mem_pow_of_int_pow_dvd v 48463 liftRoot 36551 2
    v_ramification theta_sub_root_mem
  · apply derivative_not_mem
    norm_num [liftRoot, K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]
  · norm_num [liftRoot]
  · norm_num [liftRoot, K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]

private theorem two_not_mem : (2 : R) ∉ v.asIdeal := by
  intro hm
  have hd := int_pow_dvd_of_map_mem_pow v 48463 2 1 v_ramification (by simpa using hm)
  norm_num at hd

private theorem int_mem_of_dvd (a : ℤ) (h : (48463 : ℤ) ∣ a) :
    z a ∈ v.asIdeal := by
  simpa using Ideal.dvd_span_singleton.mp
    (prime_pow_dvd_span_of_int_pow_dvd v 48463 a 1 v_ramification (by simpa using h))

/-- The evaluation of the integral factor at the integer Hensel lift. -/
def linearValue (x : ℤ × ℕ) : ℤ :=
  x.1 * K28Cubic.c1 - ((x.2 : ℤ) + 1) * (K28Cubic.k + liftRoot)

/-- Extract at most one power of 48463, since only precision two is used.
A row with higher valuation would give zero residue and could not pass the
final nonzero square-residue check. -/
def rowExponent (x : ℤ × ℕ) : ℕ :=
  if (48463 : ℤ) ∣ linearValue x then 1 else 0

def rowDigit (x : ℤ × ℕ) : ℤ :=
  linearValue x / (48463 : ℤ) ^ rowExponent x

def chunkStats (xs : List (ℤ × ℕ)) : ℕ × ZMod 48463 :=
  ((xs.map rowExponent).sum, (xs.map fun x => (rowDigit x : ZMod 48463)).prod)

def chunksStats (xss : List (List (ℤ × ℕ))) : ℕ × ZMod 48463 :=
  ((xss.map fun xs => (chunkStats xs).1).sum, (xss.map fun xs => (chunkStats xs).2).prod)

private theorem chunksStats_flatten (xss : List (List (ℤ × ℕ))) :
    chunksStats xss = chunkStats xss.flatten := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    apply Prod.ext
    · simpa only [chunksStats, chunkStats, List.map_cons, List.sum_cons, List.flatten_cons,
        List.map_append, List.sum_append] using
        congrArg (fun e : ℕ × ZMod 48463 => (xs.map rowExponent).sum + e.1) ih
    · simpa only [chunksStats, chunkStats, List.map_cons, List.prod_cons, List.flatten_cons,
        List.map_append, List.prod_append] using
        congrArg (fun d : ℕ × ZMod 48463 => (chunkStats xs).2 * d.2) ih

private theorem row_mem (x : ℤ × ℕ) :
    integralFactor x.1 x.2 - (48463 : R) ^ rowExponent x * z (rowDigit x) ∈
      v.asIdeal ^ (rowExponent x + 1) := by
  let a : ℤ := x.1 * K28Cubic.c1 - ((x.2 : ℤ) + 1) * K28Cubic.k
  let b : ℤ := -((x.2 : ℤ) + 1)
  have hfactor : integralFactor x.1 x.2 - z (linearValue x) =
      z b * (K28PrimeThree.theta - z liftRoot) := by
    rw [integralFactor_eq_linear]
    change z a + z b * K28PrimeThree.theta - z (linearValue x) = _
    rw [show linearValue x = a + b * liftRoot by dsimp [linearValue, a, b]; ring,
      map_add, map_mul]
    ring
  have hd : (48463 : ℤ) ^ rowExponent x ∣ linearValue x := by
    unfold rowExponent
    split
    · simpa
    · simp
  have hd' : (48463 : ℤ) ^ rowExponent x * rowDigit x = linearValue x := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel hd
  have hn : rowExponent x + 1 ≤ 2 := by
    unfold rowExponent
    split <;> decide
  have hx : integralFactor x.1 x.2 - z (linearValue x) ∈
      v.asIdeal ^ (rowExponent x + 1) := by
    rw [hfactor]
    exact Ideal.pow_le_pow_right hn (Ideal.mul_mem_left _ _ theta_sub_lift_mem)
  have hz : z (linearValue x) = (48463 : R) ^ rowExponent x * z (rowDigit x) := by
    rw [← hd', map_mul, map_pow]
    norm_num
  rwa [hz] at hx

private theorem digit_prod_sub_mem (xs : List (ℤ × ℕ)) (u : ℤ)
    (h : (chunkStats xs).2 = (u : ZMod 48463)) :
    (xs.map (fun x => z (rowDigit x))).prod - z u ∈ v.asIdeal := by
  have hCast : (Int.castRingHom (ZMod 48463)) (xs.map rowDigit).prod =
      (chunkStats xs).2 := by
    rw [map_list_prod, List.map_map]
    rfl
  have hEq : (((xs.map rowDigit).prod : ℤ) : ZMod 48463) = (u : ZMod 48463) :=
    hCast.trans h
  have hd : (48463 : ℤ) ∣ (xs.map rowDigit).prod - u :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub u ((xs.map rowDigit).prod) 48463).mp hEq.symm
  simpa only [map_sub, map_list_prod, List.map_map, Function.comp_def] using int_mem_of_dvd _ hd

/-- One normalized aggregate suffices: remove an even power of the uniformizer
48463 and lift the single invertible square residue using the odd-local theorem. -/
theorem isSquare_of_chunksStats (xss : List (List (ℤ × ℕ))) (half : ℕ) (r s : ℤ)
    (hrs : (48463 : ℤ) ∣ r * s - 1)
    (h : chunksStats xss = (2 * half, ((r * r : ℤ) : ZMod 48463))) :
    IsSquare (algebraMap K28Cubic.K (New.LocField v)
      (algebraMap R K28Cubic.K (integralProduct xss.flatten))) := by
  let f (x : ℤ × ℕ) : R × ℕ × R := (integralFactor x.1 x.2, rowExponent x, z (rowDigit x))
  let rows := xss.flatten.map f
  have hStats := (chunksStats_flatten xss).symm.trans h
  have hRows : ∀ x ∈ rows, x.1 - (48463 : R) ^ x.2.1 * x.2.2 ∈ v.asIdeal ^ (x.2.1 + 1) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact row_mem y
  have hSum : (rows.map fun x => x.2.1).sum = 2 * half := by
    simpa only [rows, List.map_map, Function.comp_def, f, chunkStats] using congrArg Prod.fst hStats
  have hResidue : (rows.map fun x => x.2.2).prod - z r * z r ∈ v.asIdeal := by
    have hd := digit_prod_sub_mem xss.flatten (r * r) (congrArg Prod.snd hStats)
    simpa only [rows, List.map_map, Function.comp_def, f, map_mul] using hd
  have hInv : z r * z s - 1 ∈ v.asIdeal := by
    simpa only [map_sub, map_mul, map_one] using int_mem_of_dvd _ hrs
  have hs := LocalSquareFive.isSquare_algebraMap_prod_of_row_certificates_residue
    v 48463 two_not_mem inferInstance v_ramification rows half (z r) (z s) hInv hSum hResidue hRows
  simpa only [rows, List.map_map, Function.comp_def, f, integralProduct] using hs

#print axioms isSquare_of_chunksStats

end Elkies28.K28Small48463.Simple.Prime48463Root36551
