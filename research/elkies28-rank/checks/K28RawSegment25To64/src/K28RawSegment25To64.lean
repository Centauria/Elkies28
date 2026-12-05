import K28RawSegment67
import K28RawSegment71
import K28RawSegment83
import K28RawSegment89
import K28RawSegment101
import K28RawSegment103
import K28RawSegment107
import K28RawSegment109
import K28RawSegment131
import K28RawSegment137
import K28RawSegment139
import K28RawSegment157
import K28RawSegment163
import K28RawSegment173
import K28RawSegment181
import K28RawSegment193
import K28RawSegment197
import K28RawSegment211
import K28RawSegment227
import K28RawSegment229
import K28RawSegment239
import K28RawSegment251
import K28RawSegment257
import K28RawSegment263
import K28RawSegment269
import K28RawSegment271

set_option maxRecDepth 10000

open Polynomial NumberField IsDedekindDomain

namespace Elkies28.K28RawSegment25To64

noncomputable section

open Elkies28.K28RawSegment

/-- The forty literal raw columns 25--64, in raw-file order (not root-sorted).
All split-fibre triples retain their literal raw-file order; no root sorting is used. -/
noncomputable def rawSegment : Fin 40 → HeightOneSpectrum (𝓞 K28Cubic.K) :=
  ![Elkies28.K28RawSegment67.v34, Elkies28.K28RawSegment71.v20, Elkies28.K28RawSegment83.v43, Elkies28.K28RawSegment89.v29, Elkies28.K28RawSegment101.v72, Elkies28.K28RawSegment103.v90, Elkies28.K28RawSegment107.v30, Elkies28.K28RawSegment107.v75, Elkies28.K28RawSegment107.v2, Elkies28.K28RawSegment109.v92, Elkies28.K28RawSegment131.v38, Elkies28.K28RawSegment131.v15, Elkies28.K28RawSegment131.v78, Elkies28.K28RawSegment137.v130, Elkies28.K28RawSegment137.v23, Elkies28.K28RawSegment137.v121, Elkies28.K28RawSegment139.v126, Elkies28.K28RawSegment157.v49, Elkies28.K28RawSegment163.v123, Elkies28.K28RawSegment173.v93, Elkies28.K28RawSegment181.v135, Elkies28.K28RawSegment193.v102, Elkies28.K28RawSegment197.v76, Elkies28.K28RawSegment211.v194, Elkies28.K28RawSegment211.v13, Elkies28.K28RawSegment211.v4, Elkies28.K28RawSegment227.v138, Elkies28.K28RawSegment229.v31, Elkies28.K28RawSegment239.v190, Elkies28.K28RawSegment251.v210, Elkies28.K28RawSegment251.v136, Elkies28.K28RawSegment251.v156, Elkies28.K28RawSegment257.v215, Elkies28.K28RawSegment263.v37, Elkies28.K28RawSegment269.v141, Elkies28.K28RawSegment269.v57, Elkies28.K28RawSegment269.v71, Elkies28.K28RawSegment271.v85, Elkies28.K28RawSegment271.v177, Elkies28.K28RawSegment271.v9]

/-- Zero-based positions in `FullMatrix/data/Columns.txt`. -/
def rawColumn : Fin 40 → ℕ := ![25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64]

/-- The rational prime below each actual maximal-order prime ideal. -/
def residuePrime : Fin 40 → ℕ := ![67, 71, 83, 89, 101, 103, 107, 107, 107, 109, 131, 131, 131, 137, 137, 137, 139, 157, 163, 173, 181, 193, 197, 211, 211, 211, 227, 229, 239, 251, 251, 251, 257, 263, 269, 269, 269, 271, 271, 271]

/-- The literal raw `r` label; no positional root sorting is used. -/
def rawTag : Fin 40 → ℕ := ![51, 62, 16, 3, 56, 32, 16, 33, 72, 97, 0, 60, 95, 49, 102, 129, 48, 93, 128, 133, 91, 105, 164, 19, 157, 200, 117, 45, 43, 23, 103, 156, 205, 23, 2, 115, 141, 16, 133, 155]

/-- The translated root `t = -(c1*r+k)` modulo the rational prime. -/
def translatedRoot : Fin 40 → ℤ := ![34, 20, 43, 29, 72, 90, 30, 75, 2, 92, 38, 15, 78, 130, 23, 121, 126, 49, 123, 93, 135, 102, 76, 194, 13, 4, 138, 31, 190, 210, 136, 156, 215, 37, 141, 57, 71, 85, 177, 9]

/-- The induced elements of the genuine ordinary ideal class group. -/
noncomputable def ordinaryClassSegment (i : Fin 40) : ClassGroup (𝓞 K28Cubic.K) :=
  (rawSegment i).classGroupMk

@[simp] theorem rawColumn_eq (i : Fin 40) : rawColumn i = 25 + i.val := by
  fin_cases i <;> rfl

theorem rawColumn_injective : Function.Injective rawColumn := by
  intro i j hij
  rw [rawColumn_eq, rawColumn_eq] at hij
  exact Fin.ext (by omega)

theorem rawSegment_mem_primesOver (i : Fin 40) :
    (rawSegment i).asIdeal ∈
      (Ideal.span {((residuePrime i : ℕ) : ℤ)}).primesOver (𝓞 K28Cubic.K) := by
  fin_cases i
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment67.v34] using
      Elkies28.K28RawSegment67.prime34.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment71.v20] using
      Elkies28.K28RawSegment71.prime20.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment83.v43] using
      Elkies28.K28RawSegment83.prime43.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment89.v29] using
      Elkies28.K28RawSegment89.prime29.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment101.v72] using
      Elkies28.K28RawSegment101.prime72.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment103.v90] using
      Elkies28.K28RawSegment103.prime90.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v30] using
      Elkies28.K28RawSegment107.prime30.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v75] using
      Elkies28.K28RawSegment107.prime75.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v2] using
      Elkies28.K28RawSegment107.prime2.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment109.v92] using
      Elkies28.K28RawSegment109.prime92.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v38] using
      Elkies28.K28RawSegment131.prime38.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v15] using
      Elkies28.K28RawSegment131.prime15.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v78] using
      Elkies28.K28RawSegment131.prime78.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v130] using
      Elkies28.K28RawSegment137.prime130.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v23] using
      Elkies28.K28RawSegment137.prime23.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v121] using
      Elkies28.K28RawSegment137.prime121.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment139.v126] using
      Elkies28.K28RawSegment139.prime126.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment157.v49] using
      Elkies28.K28RawSegment157.prime49.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment163.v123] using
      Elkies28.K28RawSegment163.prime123.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment173.v93] using
      Elkies28.K28RawSegment173.prime93.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment181.v135] using
      Elkies28.K28RawSegment181.prime135.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment193.v102] using
      Elkies28.K28RawSegment193.prime102.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment197.v76] using
      Elkies28.K28RawSegment197.prime76.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v194] using
      Elkies28.K28RawSegment211.prime194.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v13] using
      Elkies28.K28RawSegment211.prime13.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v4] using
      Elkies28.K28RawSegment211.prime4.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment227.v138] using
      Elkies28.K28RawSegment227.prime138.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment229.v31] using
      Elkies28.K28RawSegment229.prime31.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment239.v190] using
      Elkies28.K28RawSegment239.prime190.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v210] using
      Elkies28.K28RawSegment251.prime210.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v136] using
      Elkies28.K28RawSegment251.prime136.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v156] using
      Elkies28.K28RawSegment251.prime156.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment257.v215] using
      Elkies28.K28RawSegment257.prime215.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment263.v37] using
      Elkies28.K28RawSegment263.prime37.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v141] using
      Elkies28.K28RawSegment269.prime141.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v57] using
      Elkies28.K28RawSegment269.prime57.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v71] using
      Elkies28.K28RawSegment269.prime71.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v85] using
      Elkies28.K28RawSegment271.prime85.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v177] using
      Elkies28.K28RawSegment271.prime177.2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v9] using
      Elkies28.K28RawSegment271.prime9.2

theorem rawSegment_inertiaDeg (i : Fin 40) :
    (rawSegment i).asIdeal.inertiaDeg ℤ = 1 := by
  fin_cases i
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment67.v34] using
      Elkies28.K28RawSegment67.prime34_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment71.v20] using
      Elkies28.K28RawSegment71.prime20_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment83.v43] using
      Elkies28.K28RawSegment83.prime43_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment89.v29] using
      Elkies28.K28RawSegment89.prime29_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment101.v72] using
      Elkies28.K28RawSegment101.prime72_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment103.v90] using
      Elkies28.K28RawSegment103.prime90_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v30] using
      Elkies28.K28RawSegment107.prime30_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v75] using
      Elkies28.K28RawSegment107.prime75_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v2] using
      Elkies28.K28RawSegment107.prime2_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment109.v92] using
      Elkies28.K28RawSegment109.prime92_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v38] using
      Elkies28.K28RawSegment131.prime38_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v15] using
      Elkies28.K28RawSegment131.prime15_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v78] using
      Elkies28.K28RawSegment131.prime78_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v130] using
      Elkies28.K28RawSegment137.prime130_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v23] using
      Elkies28.K28RawSegment137.prime23_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v121] using
      Elkies28.K28RawSegment137.prime121_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment139.v126] using
      Elkies28.K28RawSegment139.prime126_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment157.v49] using
      Elkies28.K28RawSegment157.prime49_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment163.v123] using
      Elkies28.K28RawSegment163.prime123_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment173.v93] using
      Elkies28.K28RawSegment173.prime93_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment181.v135] using
      Elkies28.K28RawSegment181.prime135_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment193.v102] using
      Elkies28.K28RawSegment193.prime102_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment197.v76] using
      Elkies28.K28RawSegment197.prime76_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v194] using
      Elkies28.K28RawSegment211.prime194_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v13] using
      Elkies28.K28RawSegment211.prime13_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v4] using
      Elkies28.K28RawSegment211.prime4_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment227.v138] using
      Elkies28.K28RawSegment227.prime138_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment229.v31] using
      Elkies28.K28RawSegment229.prime31_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment239.v190] using
      Elkies28.K28RawSegment239.prime190_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v210] using
      Elkies28.K28RawSegment251.prime210_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v136] using
      Elkies28.K28RawSegment251.prime136_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v156] using
      Elkies28.K28RawSegment251.prime156_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment257.v215] using
      Elkies28.K28RawSegment257.prime215_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment263.v37] using
      Elkies28.K28RawSegment263.prime37_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v141] using
      Elkies28.K28RawSegment269.prime141_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v57] using
      Elkies28.K28RawSegment269.prime57_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v71] using
      Elkies28.K28RawSegment269.prime71_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v85] using
      Elkies28.K28RawSegment271.prime85_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v177] using
      Elkies28.K28RawSegment271.prime177_inertia
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v9] using
      Elkies28.K28RawSegment271.prime9_inertia

theorem rawSegment_absNorm (i : Fin 40) :
    (rawSegment i).asIdeal.absNorm = residuePrime i := by
  fin_cases i
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment67.v34] using
      Elkies28.K28RawSegment67.absNorm_prime34
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment71.v20] using
      Elkies28.K28RawSegment71.absNorm_prime20
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment83.v43] using
      Elkies28.K28RawSegment83.absNorm_prime43
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment89.v29] using
      Elkies28.K28RawSegment89.absNorm_prime29
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment101.v72] using
      Elkies28.K28RawSegment101.absNorm_prime72
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment103.v90] using
      Elkies28.K28RawSegment103.absNorm_prime90
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v30] using
      Elkies28.K28RawSegment107.absNorm_prime30
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v75] using
      Elkies28.K28RawSegment107.absNorm_prime75
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v2] using
      Elkies28.K28RawSegment107.absNorm_prime2
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment109.v92] using
      Elkies28.K28RawSegment109.absNorm_prime92
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v38] using
      Elkies28.K28RawSegment131.absNorm_prime38
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v15] using
      Elkies28.K28RawSegment131.absNorm_prime15
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v78] using
      Elkies28.K28RawSegment131.absNorm_prime78
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v130] using
      Elkies28.K28RawSegment137.absNorm_prime130
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v23] using
      Elkies28.K28RawSegment137.absNorm_prime23
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v121] using
      Elkies28.K28RawSegment137.absNorm_prime121
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment139.v126] using
      Elkies28.K28RawSegment139.absNorm_prime126
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment157.v49] using
      Elkies28.K28RawSegment157.absNorm_prime49
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment163.v123] using
      Elkies28.K28RawSegment163.absNorm_prime123
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment173.v93] using
      Elkies28.K28RawSegment173.absNorm_prime93
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment181.v135] using
      Elkies28.K28RawSegment181.absNorm_prime135
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment193.v102] using
      Elkies28.K28RawSegment193.absNorm_prime102
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment197.v76] using
      Elkies28.K28RawSegment197.absNorm_prime76
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v194] using
      Elkies28.K28RawSegment211.absNorm_prime194
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v13] using
      Elkies28.K28RawSegment211.absNorm_prime13
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v4] using
      Elkies28.K28RawSegment211.absNorm_prime4
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment227.v138] using
      Elkies28.K28RawSegment227.absNorm_prime138
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment229.v31] using
      Elkies28.K28RawSegment229.absNorm_prime31
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment239.v190] using
      Elkies28.K28RawSegment239.absNorm_prime190
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v210] using
      Elkies28.K28RawSegment251.absNorm_prime210
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v136] using
      Elkies28.K28RawSegment251.absNorm_prime136
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v156] using
      Elkies28.K28RawSegment251.absNorm_prime156
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment257.v215] using
      Elkies28.K28RawSegment257.absNorm_prime215
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment263.v37] using
      Elkies28.K28RawSegment263.absNorm_prime37
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v141] using
      Elkies28.K28RawSegment269.absNorm_prime141
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v57] using
      Elkies28.K28RawSegment269.absNorm_prime57
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v71] using
      Elkies28.K28RawSegment269.absNorm_prime71
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v85] using
      Elkies28.K28RawSegment271.absNorm_prime85
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v177] using
      Elkies28.K28RawSegment271.absNorm_prime177
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v9] using
      Elkies28.K28RawSegment271.absNorm_prime9

theorem rawSegment_eq_span (i : Fin 40) :
    (rawSegment i).asIdeal = Ideal.span {((residuePrime i : ℕ) : 𝓞 K28Cubic.K),
      aeval Elkies28.K28PrimeThree.theta (X - C (translatedRoot i))} := by
  fin_cases i
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment67.v34,
      Elkies28.K28RawSegment67.Q34, Elkies28.K28RawSegment67.t34] using
      Elkies28.K28RawSegment67.prime34_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment71.v20,
      Elkies28.K28RawSegment71.Q20, Elkies28.K28RawSegment71.t20] using
      Elkies28.K28RawSegment71.prime20_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment83.v43,
      Elkies28.K28RawSegment83.Q43, Elkies28.K28RawSegment83.t43] using
      Elkies28.K28RawSegment83.prime43_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment89.v29,
      Elkies28.K28RawSegment89.Q29, Elkies28.K28RawSegment89.t29] using
      Elkies28.K28RawSegment89.prime29_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment101.v72,
      Elkies28.K28RawSegment101.Q72, Elkies28.K28RawSegment101.t72] using
      Elkies28.K28RawSegment101.prime72_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment103.v90,
      Elkies28.K28RawSegment103.Q90, Elkies28.K28RawSegment103.t90] using
      Elkies28.K28RawSegment103.prime90_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v30,
      Elkies28.K28RawSegment107.Q30, Elkies28.K28RawSegment107.t30] using
      Elkies28.K28RawSegment107.prime30_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v75,
      Elkies28.K28RawSegment107.Q75, Elkies28.K28RawSegment107.t75] using
      Elkies28.K28RawSegment107.prime75_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment107.v2,
      Elkies28.K28RawSegment107.Q2, Elkies28.K28RawSegment107.t2] using
      Elkies28.K28RawSegment107.prime2_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment109.v92,
      Elkies28.K28RawSegment109.Q92, Elkies28.K28RawSegment109.t92] using
      Elkies28.K28RawSegment109.prime92_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v38,
      Elkies28.K28RawSegment131.Q38, Elkies28.K28RawSegment131.t38] using
      Elkies28.K28RawSegment131.prime38_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v15,
      Elkies28.K28RawSegment131.Q15, Elkies28.K28RawSegment131.t15] using
      Elkies28.K28RawSegment131.prime15_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment131.v78,
      Elkies28.K28RawSegment131.Q78, Elkies28.K28RawSegment131.t78] using
      Elkies28.K28RawSegment131.prime78_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v130,
      Elkies28.K28RawSegment137.Q130, Elkies28.K28RawSegment137.t130] using
      Elkies28.K28RawSegment137.prime130_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v23,
      Elkies28.K28RawSegment137.Q23, Elkies28.K28RawSegment137.t23] using
      Elkies28.K28RawSegment137.prime23_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment137.v121,
      Elkies28.K28RawSegment137.Q121, Elkies28.K28RawSegment137.t121] using
      Elkies28.K28RawSegment137.prime121_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment139.v126,
      Elkies28.K28RawSegment139.Q126, Elkies28.K28RawSegment139.t126] using
      Elkies28.K28RawSegment139.prime126_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment157.v49,
      Elkies28.K28RawSegment157.Q49, Elkies28.K28RawSegment157.t49] using
      Elkies28.K28RawSegment157.prime49_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment163.v123,
      Elkies28.K28RawSegment163.Q123, Elkies28.K28RawSegment163.t123] using
      Elkies28.K28RawSegment163.prime123_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment173.v93,
      Elkies28.K28RawSegment173.Q93, Elkies28.K28RawSegment173.t93] using
      Elkies28.K28RawSegment173.prime93_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment181.v135,
      Elkies28.K28RawSegment181.Q135, Elkies28.K28RawSegment181.t135] using
      Elkies28.K28RawSegment181.prime135_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment193.v102,
      Elkies28.K28RawSegment193.Q102, Elkies28.K28RawSegment193.t102] using
      Elkies28.K28RawSegment193.prime102_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment197.v76,
      Elkies28.K28RawSegment197.Q76, Elkies28.K28RawSegment197.t76] using
      Elkies28.K28RawSegment197.prime76_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v194,
      Elkies28.K28RawSegment211.Q194, Elkies28.K28RawSegment211.t194] using
      Elkies28.K28RawSegment211.prime194_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v13,
      Elkies28.K28RawSegment211.Q13, Elkies28.K28RawSegment211.t13] using
      Elkies28.K28RawSegment211.prime13_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment211.v4,
      Elkies28.K28RawSegment211.Q4, Elkies28.K28RawSegment211.t4] using
      Elkies28.K28RawSegment211.prime4_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment227.v138,
      Elkies28.K28RawSegment227.Q138, Elkies28.K28RawSegment227.t138] using
      Elkies28.K28RawSegment227.prime138_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment229.v31,
      Elkies28.K28RawSegment229.Q31, Elkies28.K28RawSegment229.t31] using
      Elkies28.K28RawSegment229.prime31_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment239.v190,
      Elkies28.K28RawSegment239.Q190, Elkies28.K28RawSegment239.t190] using
      Elkies28.K28RawSegment239.prime190_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v210,
      Elkies28.K28RawSegment251.Q210, Elkies28.K28RawSegment251.t210] using
      Elkies28.K28RawSegment251.prime210_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v136,
      Elkies28.K28RawSegment251.Q136, Elkies28.K28RawSegment251.t136] using
      Elkies28.K28RawSegment251.prime136_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment251.v156,
      Elkies28.K28RawSegment251.Q156, Elkies28.K28RawSegment251.t156] using
      Elkies28.K28RawSegment251.prime156_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment257.v215,
      Elkies28.K28RawSegment257.Q215, Elkies28.K28RawSegment257.t215] using
      Elkies28.K28RawSegment257.prime215_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment263.v37,
      Elkies28.K28RawSegment263.Q37, Elkies28.K28RawSegment263.t37] using
      Elkies28.K28RawSegment263.prime37_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v141,
      Elkies28.K28RawSegment269.Q141, Elkies28.K28RawSegment269.t141] using
      Elkies28.K28RawSegment269.prime141_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v57,
      Elkies28.K28RawSegment269.Q57, Elkies28.K28RawSegment269.t57] using
      Elkies28.K28RawSegment269.prime57_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment269.v71,
      Elkies28.K28RawSegment269.Q71, Elkies28.K28RawSegment269.t71] using
      Elkies28.K28RawSegment269.prime71_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v85,
      Elkies28.K28RawSegment271.Q85, Elkies28.K28RawSegment271.t85] using
      Elkies28.K28RawSegment271.prime85_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v177,
      Elkies28.K28RawSegment271.Q177, Elkies28.K28RawSegment271.t177] using
      Elkies28.K28RawSegment271.prime177_eq_span
  · simpa [rawSegment, residuePrime, translatedRoot,
      Elkies28.K28RawSegment271.v9,
      Elkies28.K28RawSegment271.Q9, Elkies28.K28RawSegment271.t9] using
      Elkies28.K28RawSegment271.prime9_eq_span

/-- Uniform finite-field check of the root/sign convention for all thirteen columns. -/
theorem rawSegment_root_transform (i : Fin 40) :
    -((K28Cubic.c1 : ZMod (residuePrime i)) * (rawTag i : ZMod (residuePrime i)) +
      (K28Cubic.k : ZMod (residuePrime i))) =
        (translatedRoot i : ZMod (residuePrime i)) := by
  fin_cases i <;> decide

/-- Every raw tag really is a root of the original nonmonic model. -/
theorem rawSegment_rawEval (i : Fin 40) :
    rawEval (residuePrime i) (rawTag i : ZMod (residuePrime i)) = 0 := by
  fin_cases i <;> decide

/-- Every translated root really is a root of the monic model. -/
theorem rawSegment_hEval (i : Fin 40) :
    hEval (residuePrime i) (translatedRoot i : ZMod (residuePrime i)) = 0 := by
  fin_cases i <;> decide

/-- Scalar raw row 133647 transported to the unified indexing: positions 6,7,8. -/
theorem raw_row_133647_segment :
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 6) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 7) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 8) = 0 := by
  simpa [ordinaryClassSegment, rawSegment, Elkies28.K28RawSegment107.rawFibre107] using
    Elkies28.K28RawSegment107.raw_row_133647_family

/-- Scalar raw row 133648 transported to the unified indexing: positions 10,11,12. -/
theorem raw_row_133648_segment :
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 10) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 11) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 12) = 0 := by
  simpa [ordinaryClassSegment, rawSegment, Elkies28.K28RawSegment131.rawFibre131] using
    Elkies28.K28RawSegment131.raw_row_133648_family

/-- The retained linear class and its explicit quadratic complement above 67. -/
theorem scalar_segment_67_class_relation :
    ordinaryClassSegment 0 * Elkies28.K28RawSegment67.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment67.scalar_sixtySeven_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_67_class_relation

/-- The retained linear class and its explicit quadratic complement above 71. -/
theorem scalar_segment_71_class_relation :
    ordinaryClassSegment 1 * Elkies28.K28RawSegment71.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment71.scalar_seventyOne_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_71_class_relation

/-- The retained linear class and its explicit quadratic complement above 83. -/
theorem scalar_segment_83_class_relation :
    ordinaryClassSegment 2 * Elkies28.K28RawSegment83.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment83.scalar_eightyThree_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_83_class_relation

/-- The retained linear class and its explicit quadratic complement above 89. -/
theorem scalar_segment_89_class_relation :
    ordinaryClassSegment 3 * Elkies28.K28RawSegment89.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment89.scalar_eightyNine_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_89_class_relation

/-- The retained linear class and its explicit quadratic complement above 101. -/
theorem scalar_segment_101_class_relation :
    ordinaryClassSegment 4 * Elkies28.K28RawSegment101.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment101.scalar_oneHundredOne_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_101_class_relation

/-- The retained linear class and its explicit quadratic complement above 103. -/
theorem scalar_segment_103_class_relation :
    ordinaryClassSegment 5 * Elkies28.K28RawSegment103.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment103.scalar_oneHundredThree_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_103_class_relation

/-- The retained linear class and its explicit quadratic complement above 109. -/
theorem scalar_segment_109_class_relation :
    ordinaryClassSegment 9 * Elkies28.K28RawSegment109.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment109.scalar_oneHundredNine_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_109_class_relation

/-- Scalar raw row 133649 at unified positions 13,14,15. -/
theorem raw_row_133649_segment :
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 13) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 14) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 15) = 0 := by
  simpa [ordinaryClassSegment, rawSegment, Elkies28.K28RawSegment137.rawFibre137] using
    Elkies28.K28RawSegment137.raw_row_133649_family

#print axioms Elkies28.K28RawSegment25To64.raw_row_133649_segment

/-- The retained linear class and its explicit quadratic complement above 139. -/
theorem scalar_segment_139_class_relation :
    ordinaryClassSegment 16 * Elkies28.K28RawSegment139.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment139.scalar_p139_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_139_class_relation

/-- The retained linear class and its explicit quadratic complement above 157. -/
theorem scalar_segment_157_class_relation :
    ordinaryClassSegment 17 * Elkies28.K28RawSegment157.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment157.scalar_p157_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_157_class_relation

/-- The retained linear class and its explicit quadratic complement above 163. -/
theorem scalar_segment_163_class_relation :
    ordinaryClassSegment 18 * Elkies28.K28RawSegment163.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment163.scalar_p163_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_163_class_relation

/-- The retained linear class and its explicit quadratic complement above 173. -/
theorem scalar_segment_173_class_relation :
    ordinaryClassSegment 19 * Elkies28.K28RawSegment173.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment173.scalar_p173_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_173_class_relation

/-- The retained linear class and its explicit quadratic complement above 181. -/
theorem scalar_segment_181_class_relation :
    ordinaryClassSegment 20 * Elkies28.K28RawSegment181.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment181.scalar_p181_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_181_class_relation

/-- The retained linear class and its explicit quadratic complement above 193. -/
theorem scalar_segment_193_class_relation :
    ordinaryClassSegment 21 * Elkies28.K28RawSegment193.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment193.scalar_p193_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_193_class_relation

/-- The retained linear class and its explicit quadratic complement above 197. -/
theorem scalar_segment_197_class_relation :
    ordinaryClassSegment 22 * Elkies28.K28RawSegment197.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment197.scalar_p197_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_197_class_relation

/-- Scalar raw row 133650 at unified positions 23,24,25. -/
theorem raw_row_133650_segment :
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 23) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 24) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 25) = 0 := by
  simpa [ordinaryClassSegment, rawSegment, Elkies28.K28RawSegment211.rawFibre211] using
    Elkies28.K28RawSegment211.raw_row_133650_family

#print axioms Elkies28.K28RawSegment25To64.raw_row_133650_segment

/-- The retained linear class and its explicit quadratic complement above 227. -/
theorem scalar_segment_227_class_relation :
    ordinaryClassSegment 26 * Elkies28.K28RawSegment227.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment227.scalar_p227_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_227_class_relation

/-- The retained linear class and its explicit quadratic complement above 229. -/
theorem scalar_segment_229_class_relation :
    ordinaryClassSegment 27 * Elkies28.K28RawSegment229.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment229.scalar_p229_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_229_class_relation

/-- The retained linear class and its explicit quadratic complement above 239. -/
theorem scalar_segment_239_class_relation :
    ordinaryClassSegment 28 * Elkies28.K28RawSegment239.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment239.scalar_p239_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_239_class_relation

/-- Scalar raw row 133651 at unified positions 29,30,31. -/
theorem raw_row_133651_segment :
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 29) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 30) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 31) = 0 := by
  simpa [ordinaryClassSegment, rawSegment, Elkies28.K28RawSegment251.rawFibre251] using
    Elkies28.K28RawSegment251.raw_row_133651_family

#print axioms Elkies28.K28RawSegment25To64.raw_row_133651_segment

/-- The retained linear class and its explicit quadratic complement above 257. -/
theorem scalar_segment_257_class_relation :
    ordinaryClassSegment 32 * Elkies28.K28RawSegment257.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment257.scalar_p257_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_257_class_relation

/-- The retained linear class and its explicit quadratic complement above 263. -/
theorem scalar_segment_263_class_relation :
    ordinaryClassSegment 33 * Elkies28.K28RawSegment263.vQuadratic.classGroupMk = 1 := by
  simpa [ordinaryClassSegment, rawSegment] using
    Elkies28.K28RawSegment263.scalar_p263_class_relation

#print axioms Elkies28.K28RawSegment25To64.scalar_segment_263_class_relation

/-- Scalar raw row 133652 at unified positions 34,35,36. -/
theorem raw_row_133652_segment :
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 34) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 35) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 36) = 0 := by
  simpa [ordinaryClassSegment, rawSegment, Elkies28.K28RawSegment269.rawFibre269] using
    Elkies28.K28RawSegment269.raw_row_133652_family

#print axioms Elkies28.K28RawSegment25To64.raw_row_133652_segment

/-- Scalar raw row 133653 at unified positions 37,38,39. -/
theorem raw_row_133653_segment :
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 37) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 38) +
    (1 : ℤ) • Additive.ofMul (ordinaryClassSegment 39) = 0 := by
  simpa [ordinaryClassSegment, rawSegment, Elkies28.K28RawSegment271.rawFibre271] using
    Elkies28.K28RawSegment271.raw_row_133653_family

#print axioms Elkies28.K28RawSegment25To64.raw_row_133653_segment

#print sig Elkies28.K28RawSegment25To64.rawSegment
#print sig Elkies28.K28RawSegment25To64.rawColumn
#print sig Elkies28.K28RawSegment25To64.residuePrime
#print sig Elkies28.K28RawSegment25To64.rawTag
#print sig Elkies28.K28RawSegment25To64.translatedRoot
#print sig Elkies28.K28RawSegment25To64.ordinaryClassSegment
#print sig Elkies28.K28RawSegment25To64.rawSegment_mem_primesOver
#print sig Elkies28.K28RawSegment25To64.rawSegment_eq_span
#print sig Elkies28.K28RawSegment25To64.rawSegment_absNorm
#print sig Elkies28.K28RawSegment25To64.rawSegment_root_transform
#print sig Elkies28.K28RawSegment25To64.rawSegment_rawEval
#print sig Elkies28.K28RawSegment25To64.raw_row_133647_segment
#print sig Elkies28.K28RawSegment25To64.raw_row_133648_segment

#print axioms Elkies28.K28RawSegment25To64.rawSegment_mem_primesOver
#print axioms Elkies28.K28RawSegment25To64.rawSegment_inertiaDeg
#print axioms Elkies28.K28RawSegment25To64.rawSegment_absNorm
#print axioms Elkies28.K28RawSegment25To64.rawSegment_eq_span
#print axioms Elkies28.K28RawSegment25To64.rawSegment_root_transform
#print axioms Elkies28.K28RawSegment25To64.rawSegment_rawEval
#print axioms Elkies28.K28RawSegment25To64.rawSegment_hEval
#print axioms Elkies28.K28RawSegment25To64.raw_row_133647_segment
#print axioms Elkies28.K28RawSegment25To64.raw_row_133648_segment

end
end Elkies28.K28RawSegment25To64
