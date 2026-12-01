import IntermediateSquare
open Polynomial

namespace Elkies28.IntermediatePrimes
theorem delta_mod_seventeen_factor : (X ^ 3 + C 3 * X + C 8 : (ZMod 17)[X]) =
    (X + C 4) * ((X + C 4) * ((X + C 9) * 1)) := by
  have hc : (C 4 * C 9 * 2 + C 4 ^ 2 : (ZMod 17)[X]) = C 3 := by
    calc
      _ = C ((4 * 9 * 2 + 4 ^ 2 : ZMod 17)) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]
      _ = C 3 := by congr 1
  have hq : (C 4 * 2 + C 9 : (ZMod 17)[X]) = 0 := by
    calc
      _ = C ((4 * 2 + 9 : ZMod 17)) := by simp only [map_add, map_mul, map_ofNat]
      _ = 0 := by rw [show (4 * 2 + 9 : ZMod 17) = 0 by decide, C_0]
  have hz : (C 4 ^ 2 * C 9 : (ZMod 17)[X]) = C 8 := by
    calc
      _ = C ((4 ^ 2 * 9 : ZMod 17)) := by simp only [map_mul, map_pow]
      _ = C 8 := by congr 1
  symm
  calc
    (X + (C 4 : (ZMod 17)[X])) * ((X + C 4) * ((X + C 9) * 1)) =
      X ^ 3 + (C 4 * 2 + C 9) * X ^ 2 +
        (C 4 * C 9 * 2 + C 4 ^ 2) * X + C 4 ^ 2 * C 9 := by ring
    _ = X ^ 3 + C 3 * X + C 8 := by rw [hq, hc, hz]; simp

theorem delta_mod_nineteen_factor : (X ^ 3 + C 2 * X ^ 2 + C 12 * X + C 4 : (ZMod 19)[X]) =
    (X + C 4) * ((X + C 18) * ((X + C 18) * 1)) := by
  have hc : (C 4 + C 18 * 2 : (ZMod 19)[X]) = C 2 := by
    calc
      _ = C ((4 + 18 * 2 : ZMod 19)) := by simp only [map_add, map_mul, map_ofNat]
      _ = C 2 := by congr 1
  have hq : (C 4 * C 18 * 2 + C 18 ^ 2 : (ZMod 19)[X]) = C 12 := by
    calc
      _ = C ((4 * 18 * 2 + 18 ^ 2 : ZMod 19)) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]
      _ = C 12 := by congr 1
  have hz : (C 4 * C 18 ^ 2 : (ZMod 19)[X]) = C 4 := by
    calc
      _ = C ((4 * 18 ^ 2 : ZMod 19)) := by simp only [map_mul, map_pow]
      _ = C 4 := by congr 1
  symm
  calc
    (X + (C 4 : (ZMod 19)[X])) * ((X + C 18) * ((X + C 18) * 1)) =
      X ^ 3 + (C 4 + C 18 * 2) * X ^ 2 +
        (C 4 * C 18 * 2 + C 18 ^ 2) * X + C 4 * C 18 ^ 2 := by ring
    _ = X ^ 3 + C 2 * X ^ 2 + C 12 * X + C 4 := by rw [hc, hq, hz]

end Elkies28.IntermediatePrimes
