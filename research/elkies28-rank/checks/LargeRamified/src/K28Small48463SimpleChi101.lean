import K28Small48463Simple

open scoped nonZeroDivisors
open Polynomial NumberField IsDedekindDomain UniqueFactorizationMonoid Module
namespace Elkies28.K28Small48463.Simple.Prime48463Root36551
noncomputable section
open Elkies28.K28PrimeThree Elkies28.K28KummerWitnessData Elkies28.K28Evenness
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option linter.unusedSimpArgs false

lemma chi101_chunk_000_filter : chi101_chunk_000.filter selected = [] := by decide +kernel

lemma chi101_chunk_000_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_000))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_000_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_001_filter : chi101_chunk_001.filter selected = [] := by decide +kernel

lemma chi101_chunk_001_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_001))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_001_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_002_filter : chi101_chunk_002.filter selected = [] := by decide +kernel

lemma chi101_chunk_002_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_002))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_002_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_003_filter : chi101_chunk_003.filter selected = [] := by decide +kernel

lemma chi101_chunk_003_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_003))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_003_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_004_filter : chi101_chunk_004.filter selected = [] := by decide +kernel

lemma chi101_chunk_004_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_004))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_004_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_005_filter : chi101_chunk_005.filter selected = [] := by decide +kernel

lemma chi101_chunk_005_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_005))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_005_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_006_filter : chi101_chunk_006.filter selected = [] := by decide +kernel

lemma chi101_chunk_006_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_006))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_006_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_007_filter : chi101_chunk_007.filter selected = [] := by decide +kernel

lemma chi101_chunk_007_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_007))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_007_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_008_filter : chi101_chunk_008.filter selected = [] := by decide +kernel

lemma chi101_chunk_008_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_008))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_008_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_009_filter : chi101_chunk_009.filter selected = [] := by decide +kernel

lemma chi101_chunk_009_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_009))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_009_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_010_filter : chi101_chunk_010.filter selected = [(-13159598938714, 0)] := by decide +kernel

lemma chi101_chunk_010_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-13159598938714) 0))) = (1 : ℤ) := by
  apply integralFactor_count_eq (-13159598938714) 0 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_010_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_010))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_010_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_010_exception_0_count]
  norm_num

lemma chi101_chunk_011_filter : chi101_chunk_011.filter selected = [] := by decide +kernel

lemma chi101_chunk_011_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_011))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_011_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_012_filter : chi101_chunk_012.filter selected = [] := by decide +kernel

lemma chi101_chunk_012_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_012))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_012_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_013_filter : chi101_chunk_013.filter selected = [] := by decide +kernel

lemma chi101_chunk_013_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_013))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_013_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_014_filter : chi101_chunk_014.filter selected = [] := by decide +kernel

lemma chi101_chunk_014_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_014))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_014_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_015_filter : chi101_chunk_015.filter selected = [] := by decide +kernel

lemma chi101_chunk_015_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_015))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_015_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_016_filter : chi101_chunk_016.filter selected = [] := by decide +kernel

lemma chi101_chunk_016_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_016))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_016_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_017_filter : chi101_chunk_017.filter selected = [] := by decide +kernel

lemma chi101_chunk_017_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_017))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_017_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_018_filter : chi101_chunk_018.filter selected = [] := by decide +kernel

lemma chi101_chunk_018_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_018))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_018_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_019_filter : chi101_chunk_019.filter selected = [] := by decide +kernel

lemma chi101_chunk_019_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_019))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_019_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_020_filter : chi101_chunk_020.filter selected = [] := by decide +kernel

lemma chi101_chunk_020_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_020))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_020_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_021_filter : chi101_chunk_021.filter selected = [] := by decide +kernel

lemma chi101_chunk_021_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_021))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_021_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_022_filter : chi101_chunk_022.filter selected = [] := by decide +kernel

lemma chi101_chunk_022_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_022))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_022_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_023_filter : chi101_chunk_023.filter selected = [] := by decide +kernel

lemma chi101_chunk_023_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_023))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_023_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_024_filter : chi101_chunk_024.filter selected = [] := by decide +kernel

lemma chi101_chunk_024_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_024))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_024_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_025_filter : chi101_chunk_025.filter selected = [] := by decide +kernel

lemma chi101_chunk_025_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_025))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_025_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_026_filter : chi101_chunk_026.filter selected = [] := by decide +kernel

lemma chi101_chunk_026_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_026))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_026_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_027_filter : chi101_chunk_027.filter selected = [] := by decide +kernel

lemma chi101_chunk_027_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_027))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_027_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_028_filter : chi101_chunk_028.filter selected = [] := by decide +kernel

lemma chi101_chunk_028_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_028))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_028_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_029_filter : chi101_chunk_029.filter selected = [] := by decide +kernel

lemma chi101_chunk_029_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_029))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_029_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_030_filter : chi101_chunk_030.filter selected = [] := by decide +kernel

lemma chi101_chunk_030_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_030))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_030_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_031_filter : chi101_chunk_031.filter selected = [] := by decide +kernel

lemma chi101_chunk_031_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_031))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_031_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_032_filter : chi101_chunk_032.filter selected = [] := by decide +kernel

lemma chi101_chunk_032_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_032))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_032_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_033_filter : chi101_chunk_033.filter selected = [] := by decide +kernel

lemma chi101_chunk_033_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_033))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_033_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_034_filter : chi101_chunk_034.filter selected = [] := by decide +kernel

lemma chi101_chunk_034_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_034))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_034_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_035_filter : chi101_chunk_035.filter selected = [] := by decide +kernel

lemma chi101_chunk_035_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_035))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_035_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_036_filter : chi101_chunk_036.filter selected = [] := by decide +kernel

lemma chi101_chunk_036_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_036))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_036_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_037_filter : chi101_chunk_037.filter selected = [] := by decide +kernel

lemma chi101_chunk_037_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_037))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_037_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_038_filter : chi101_chunk_038.filter selected = [] := by decide +kernel

lemma chi101_chunk_038_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_038))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_038_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_039_filter : chi101_chunk_039.filter selected = [] := by decide +kernel

lemma chi101_chunk_039_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_039))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_039_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_040_filter : chi101_chunk_040.filter selected = [] := by decide +kernel

lemma chi101_chunk_040_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_040))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_040_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_041_filter : chi101_chunk_041.filter selected = [] := by decide +kernel

lemma chi101_chunk_041_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_041))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_041_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_042_filter : chi101_chunk_042.filter selected = [] := by decide +kernel

lemma chi101_chunk_042_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_042))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_042_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_043_filter : chi101_chunk_043.filter selected = [] := by decide +kernel

lemma chi101_chunk_043_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_043))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_043_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_044_filter : chi101_chunk_044.filter selected = [] := by decide +kernel

lemma chi101_chunk_044_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_044))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_044_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_045_filter : chi101_chunk_045.filter selected = [] := by decide +kernel

lemma chi101_chunk_045_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_045))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_045_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_046_filter : chi101_chunk_046.filter selected = [] := by decide +kernel

lemma chi101_chunk_046_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_046))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_046_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_047_filter : chi101_chunk_047.filter selected = [] := by decide +kernel

lemma chi101_chunk_047_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_047))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_047_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_048_filter : chi101_chunk_048.filter selected = [] := by decide +kernel

lemma chi101_chunk_048_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_048))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_048_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_049_filter : chi101_chunk_049.filter selected = [] := by decide +kernel

lemma chi101_chunk_049_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_049))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_049_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_050_filter : chi101_chunk_050.filter selected = [] := by decide +kernel

lemma chi101_chunk_050_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_050))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_050_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_051_filter : chi101_chunk_051.filter selected = [] := by decide +kernel

lemma chi101_chunk_051_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_051))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_051_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_052_filter : chi101_chunk_052.filter selected = [] := by decide +kernel

lemma chi101_chunk_052_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_052))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_052_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_053_filter : chi101_chunk_053.filter selected = [(-7081049412312, 4)] := by decide +kernel

lemma chi101_chunk_053_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-7081049412312) 4))) = (1 : ℤ) := by
  apply integralFactor_count_eq (-7081049412312) 4 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_053_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_053))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_053_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_053_exception_0_count]
  norm_num

lemma chi101_chunk_054_filter : chi101_chunk_054.filter selected = [] := by decide +kernel

lemma chi101_chunk_054_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_054))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_054_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_055_filter : chi101_chunk_055.filter selected = [] := by decide +kernel

lemma chi101_chunk_055_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_055))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_055_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_056_filter : chi101_chunk_056.filter selected = [(-6753446014685, 1)] := by decide +kernel

lemma chi101_chunk_056_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-6753446014685) 1))) = (1 : ℤ) := by
  apply integralFactor_count_eq (-6753446014685) 1 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_056_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_056))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_056_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_056_exception_0_count]
  norm_num

lemma chi101_chunk_057_filter : chi101_chunk_057.filter selected = [] := by decide +kernel

lemma chi101_chunk_057_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_057))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_057_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_058_filter : chi101_chunk_058.filter selected = [] := by decide +kernel

lemma chi101_chunk_058_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_058))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_058_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_059_filter : chi101_chunk_059.filter selected = [] := by decide +kernel

lemma chi101_chunk_059_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_059))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_059_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_060_filter : chi101_chunk_060.filter selected = [] := by decide +kernel

lemma chi101_chunk_060_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_060))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_060_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_061_filter : chi101_chunk_061.filter selected = [] := by decide +kernel

lemma chi101_chunk_061_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_061))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_061_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_062_filter : chi101_chunk_062.filter selected = [] := by decide +kernel

lemma chi101_chunk_062_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_062))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_062_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_063_filter : chi101_chunk_063.filter selected = [] := by decide +kernel

lemma chi101_chunk_063_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_063))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_063_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_064_filter : chi101_chunk_064.filter selected = [] := by decide +kernel

lemma chi101_chunk_064_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_064))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_064_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_065_filter : chi101_chunk_065.filter selected = [] := by decide +kernel

lemma chi101_chunk_065_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_065))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_065_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_066_filter : chi101_chunk_066.filter selected = [] := by decide +kernel

lemma chi101_chunk_066_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_066))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_066_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_067_filter : chi101_chunk_067.filter selected = [] := by decide +kernel

lemma chi101_chunk_067_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_067))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_067_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_068_filter : chi101_chunk_068.filter selected = [] := by decide +kernel

lemma chi101_chunk_068_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_068))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_068_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_069_filter : chi101_chunk_069.filter selected = [] := by decide +kernel

lemma chi101_chunk_069_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_069))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_069_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_070_filter : chi101_chunk_070.filter selected = [] := by decide +kernel

lemma chi101_chunk_070_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_070))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_070_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_071_filter : chi101_chunk_071.filter selected = [] := by decide +kernel

lemma chi101_chunk_071_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_071))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_071_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_072_filter : chi101_chunk_072.filter selected = [] := by decide +kernel

lemma chi101_chunk_072_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_072))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_072_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_073_filter : chi101_chunk_073.filter selected = [] := by decide +kernel

lemma chi101_chunk_073_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_073))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_073_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_074_filter : chi101_chunk_074.filter selected = [] := by decide +kernel

lemma chi101_chunk_074_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_074))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_074_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_075_filter : chi101_chunk_075.filter selected = [] := by decide +kernel

lemma chi101_chunk_075_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_075))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_075_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_076_filter : chi101_chunk_076.filter selected = [(-4210222728921, 1)] := by decide +kernel

lemma chi101_chunk_076_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-4210222728921) 1))) = (1 : ℤ) := by
  apply integralFactor_count_eq (-4210222728921) 1 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_076_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_076))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_076_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_076_exception_0_count]
  norm_num

lemma chi101_chunk_077_filter : chi101_chunk_077.filter selected = [] := by decide +kernel

lemma chi101_chunk_077_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_077))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_077_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_078_filter : chi101_chunk_078.filter selected = [] := by decide +kernel

lemma chi101_chunk_078_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_078))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_078_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_079_filter : chi101_chunk_079.filter selected = [] := by decide +kernel

lemma chi101_chunk_079_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_079))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_079_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_080_filter : chi101_chunk_080.filter selected = [] := by decide +kernel

lemma chi101_chunk_080_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_080))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_080_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_081_filter : chi101_chunk_081.filter selected = [] := by decide +kernel

lemma chi101_chunk_081_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_081))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_081_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_082_filter : chi101_chunk_082.filter selected = [] := by decide +kernel

lemma chi101_chunk_082_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_082))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_082_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_083_filter : chi101_chunk_083.filter selected = [] := by decide +kernel

lemma chi101_chunk_083_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_083))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_083_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_084_filter : chi101_chunk_084.filter selected = [] := by decide +kernel

lemma chi101_chunk_084_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_084))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_084_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_085_filter : chi101_chunk_085.filter selected = [] := by decide +kernel

lemma chi101_chunk_085_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_085))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_085_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_086_filter : chi101_chunk_086.filter selected = [] := by decide +kernel

lemma chi101_chunk_086_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_086))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_086_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_087_filter : chi101_chunk_087.filter selected = [] := by decide +kernel

lemma chi101_chunk_087_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_087))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_087_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_088_filter : chi101_chunk_088.filter selected = [(-2945906766191, 4)] := by decide +kernel

lemma chi101_chunk_088_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-2945906766191) 4))) = (1 : ℤ) := by
  apply integralFactor_count_eq (-2945906766191) 4 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_088_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_088))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_088_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_088_exception_0_count]
  norm_num

lemma chi101_chunk_089_filter : chi101_chunk_089.filter selected = [] := by decide +kernel

lemma chi101_chunk_089_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_089))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_089_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_090_filter : chi101_chunk_090.filter selected = [] := by decide +kernel

lemma chi101_chunk_090_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_090))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_090_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_091_filter : chi101_chunk_091.filter selected = [] := by decide +kernel

lemma chi101_chunk_091_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_091))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_091_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_092_filter : chi101_chunk_092.filter selected = [] := by decide +kernel

lemma chi101_chunk_092_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_092))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_092_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_093_filter : chi101_chunk_093.filter selected = [] := by decide +kernel

lemma chi101_chunk_093_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_093))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_093_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_094_filter : chi101_chunk_094.filter selected = [(-2439556150971, 0)] := by decide +kernel

lemma chi101_chunk_094_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-2439556150971) 0))) = (1 : ℤ) := by
  apply integralFactor_count_eq (-2439556150971) 0 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_094_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_094))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_094_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_094_exception_0_count]
  norm_num

lemma chi101_chunk_095_filter : chi101_chunk_095.filter selected = [] := by decide +kernel

lemma chi101_chunk_095_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_095))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_095_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_096_filter : chi101_chunk_096.filter selected = [] := by decide +kernel

lemma chi101_chunk_096_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_096))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_096_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_097_filter : chi101_chunk_097.filter selected = [] := by decide +kernel

lemma chi101_chunk_097_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_097))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_097_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_098_filter : chi101_chunk_098.filter selected = [] := by decide +kernel

lemma chi101_chunk_098_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_098))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_098_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_099_filter : chi101_chunk_099.filter selected = [(-1968451059622, 0)] := by decide +kernel

lemma chi101_chunk_099_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-1968451059622) 0))) = (1 : ℤ) := by
  apply integralFactor_count_eq (-1968451059622) 0 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_099_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_099))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_099_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_099_exception_0_count]
  norm_num

lemma chi101_chunk_100_filter : chi101_chunk_100.filter selected = [(-1844196067021, 1)] := by decide +kernel

lemma chi101_chunk_100_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (-1844196067021) 1))) = (1 : ℤ) := by
  apply integralFactor_count_eq (-1844196067021) 1 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_100_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_100))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_100_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_100_exception_0_count]
  norm_num

lemma chi101_chunk_101_filter : chi101_chunk_101.filter selected = [] := by decide +kernel

lemma chi101_chunk_101_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_101))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_101_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_102_filter : chi101_chunk_102.filter selected = [] := by decide +kernel

lemma chi101_chunk_102_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_102))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_102_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_103_filter : chi101_chunk_103.filter selected = [] := by decide +kernel

lemma chi101_chunk_103_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_103))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_103_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_104_filter : chi101_chunk_104.filter selected = [] := by decide +kernel

lemma chi101_chunk_104_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_104))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_104_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_105_filter : chi101_chunk_105.filter selected = [] := by decide +kernel

lemma chi101_chunk_105_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_105))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_105_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_106_filter : chi101_chunk_106.filter selected = [] := by decide +kernel

lemma chi101_chunk_106_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_106))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_106_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_107_filter : chi101_chunk_107.filter selected = [] := by decide +kernel

lemma chi101_chunk_107_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_107))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_107_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_108_filter : chi101_chunk_108.filter selected = [] := by decide +kernel

lemma chi101_chunk_108_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_108))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_108_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_109_filter : chi101_chunk_109.filter selected = [] := by decide +kernel

lemma chi101_chunk_109_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_109))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_109_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_110_filter : chi101_chunk_110.filter selected = [] := by decide +kernel

lemma chi101_chunk_110_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_110))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_110_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_111_filter : chi101_chunk_111.filter selected = [] := by decide +kernel

lemma chi101_chunk_111_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_111))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_111_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_112_filter : chi101_chunk_112.filter selected = [] := by decide +kernel

lemma chi101_chunk_112_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_112))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_112_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_113_filter : chi101_chunk_113.filter selected = [] := by decide +kernel

lemma chi101_chunk_113_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_113))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_113_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_114_filter : chi101_chunk_114.filter selected = [] := by decide +kernel

lemma chi101_chunk_114_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_114))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_114_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_115_filter : chi101_chunk_115.filter selected = [] := by decide +kernel

lemma chi101_chunk_115_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_115))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_115_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_116_filter : chi101_chunk_116.filter selected = [] := by decide +kernel

lemma chi101_chunk_116_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_116))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_116_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_117_filter : chi101_chunk_117.filter selected = [] := by decide +kernel

lemma chi101_chunk_117_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_117))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_117_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_118_filter : chi101_chunk_118.filter selected = [] := by decide +kernel

lemma chi101_chunk_118_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_118))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_118_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_119_filter : chi101_chunk_119.filter selected = [] := by decide +kernel

lemma chi101_chunk_119_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_119))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_119_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_120_filter : chi101_chunk_120.filter selected = [] := by decide +kernel

lemma chi101_chunk_120_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_120))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_120_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_121_filter : chi101_chunk_121.filter selected = [] := by decide +kernel

lemma chi101_chunk_121_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_121))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_121_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_122_filter : chi101_chunk_122.filter selected = [(858286289255, 3)] := by decide +kernel

lemma chi101_chunk_122_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (858286289255) 3))) = (1 : ℤ) := by
  apply integralFactor_count_eq (858286289255) 3 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_122_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_122))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_122_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_122_exception_0_count]
  norm_num

lemma chi101_chunk_123_filter : chi101_chunk_123.filter selected = [] := by decide +kernel

lemma chi101_chunk_123_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_123))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_123_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_124_filter : chi101_chunk_124.filter selected = [] := by decide +kernel

lemma chi101_chunk_124_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_124))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_124_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_125_filter : chi101_chunk_125.filter selected = [] := by decide +kernel

lemma chi101_chunk_125_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_125))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_125_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_126_filter : chi101_chunk_126.filter selected = [] := by decide +kernel

lemma chi101_chunk_126_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_126))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_126_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_127_filter : chi101_chunk_127.filter selected = [] := by decide +kernel

lemma chi101_chunk_127_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_127))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_127_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_128_filter : chi101_chunk_128.filter selected = [] := by decide +kernel

lemma chi101_chunk_128_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_128))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_128_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_129_filter : chi101_chunk_129.filter selected = [] := by decide +kernel

lemma chi101_chunk_129_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_129))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_129_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_130_filter : chi101_chunk_130.filter selected = [] := by decide +kernel

lemma chi101_chunk_130_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_130))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_130_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_131_filter : chi101_chunk_131.filter selected = [] := by decide +kernel

lemma chi101_chunk_131_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_131))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_131_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_132_filter : chi101_chunk_132.filter selected = [(1970757014419, 1)] := by decide +kernel

lemma chi101_chunk_132_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (1970757014419) 1))) = (1 : ℤ) := by
  apply integralFactor_count_eq (1970757014419) 1 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_132_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_132))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_132_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_132_exception_0_count]
  norm_num

lemma chi101_chunk_133_filter : chi101_chunk_133.filter selected = [] := by decide +kernel

lemma chi101_chunk_133_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_133))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_133_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_134_filter : chi101_chunk_134.filter selected = [] := by decide +kernel

lemma chi101_chunk_134_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_134))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_134_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_135_filter : chi101_chunk_135.filter selected = [] := by decide +kernel

lemma chi101_chunk_135_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_135))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_135_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_136_filter : chi101_chunk_136.filter selected = [] := by decide +kernel

lemma chi101_chunk_136_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_136))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_136_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_137_filter : chi101_chunk_137.filter selected = [] := by decide +kernel

lemma chi101_chunk_137_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_137))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_137_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_138_filter : chi101_chunk_138.filter selected = [] := by decide +kernel

lemma chi101_chunk_138_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_138))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_138_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_139_filter : chi101_chunk_139.filter selected = [(2461254680519, 3)] := by decide +kernel

lemma chi101_chunk_139_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (2461254680519) 3))) = (1 : ℤ) := by
  apply integralFactor_count_eq (2461254680519) 3 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_139_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_139))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_139_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_139_exception_0_count]
  norm_num

lemma chi101_chunk_140_filter : chi101_chunk_140.filter selected = [] := by decide +kernel

lemma chi101_chunk_140_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_140))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_140_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_141_filter : chi101_chunk_141.filter selected = [] := by decide +kernel

lemma chi101_chunk_141_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_141))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_141_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_142_filter : chi101_chunk_142.filter selected = [(2714516369239, 0)] := by decide +kernel

lemma chi101_chunk_142_exception_0_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralFactor (2714516369239) 0))) = (1 : ℤ) := by
  apply integralFactor_count_eq (2714516369239) 0 (2265827190) 1 2
  · norm_num
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC]
  · norm_num
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.c1, K28Cubic.k]
  · norm_num [K28Cubic.h, K28Cubic.cubA, K28Cubic.cubC,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow]

lemma chi101_chunk_142_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_142))) = (1 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_142_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_142_exception_0_count]
  norm_num

lemma chi101_chunk_143_filter : chi101_chunk_143.filter selected = [] := by decide +kernel

lemma chi101_chunk_143_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_143))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_143_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_144_filter : chi101_chunk_144.filter selected = [] := by decide +kernel

lemma chi101_chunk_144_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_144))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_144_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_145_filter : chi101_chunk_145.filter selected = [] := by decide +kernel

lemma chi101_chunk_145_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_145))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_145_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_146_filter : chi101_chunk_146.filter selected = [] := by decide +kernel

lemma chi101_chunk_146_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_146))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_146_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_147_filter : chi101_chunk_147.filter selected = [] := by decide +kernel

lemma chi101_chunk_147_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_147))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_147_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_148_filter : chi101_chunk_148.filter selected = [] := by decide +kernel

lemma chi101_chunk_148_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_148))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_148_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_149_filter : chi101_chunk_149.filter selected = [] := by decide +kernel

lemma chi101_chunk_149_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_149))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_149_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_150_filter : chi101_chunk_150.filter selected = [] := by decide +kernel

lemma chi101_chunk_150_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_150))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_150_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_151_filter : chi101_chunk_151.filter selected = [] := by decide +kernel

lemma chi101_chunk_151_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_151))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_151_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_152_filter : chi101_chunk_152.filter selected = [] := by decide +kernel

lemma chi101_chunk_152_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_152))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_152_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_153_filter : chi101_chunk_153.filter selected = [] := by decide +kernel

lemma chi101_chunk_153_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_153))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_153_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_154_filter : chi101_chunk_154.filter selected = [] := by decide +kernel

lemma chi101_chunk_154_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_154))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_154_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_155_filter : chi101_chunk_155.filter selected = [] := by decide +kernel

lemma chi101_chunk_155_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_155))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_155_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_156_filter : chi101_chunk_156.filter selected = [] := by decide +kernel

lemma chi101_chunk_156_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_156))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_156_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

lemma chi101_chunk_157_filter : chi101_chunk_157.filter selected = [] := by decide +kernel

lemma chi101_chunk_157_count : FractionalIdeal.count K28Cubic.K v
    (FractionalIdeal.spanSingleton (𝓞 K28Cubic.K)⁰
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_chunk_157))) = (0 : ℤ) := by
  rw [count_integralProduct_filter, chi101_chunk_157_filter, count_integralProduct]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

theorem chi101_small48463_simple_even_log :
    Even (WithZero.log (v.valuation K28Cubic.K
      (chi101_integral : K28Cubic.K))) := by
  rw [chi101_integral]
  apply (even_log_valuation_coe_iff_even_count v _ (integralProduct_ne_zero chi101_data)).2
  rw [chi101_data, count_integralProduct_flatten]
  simp only [chi101_chunks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chi101_chunk_000_count, chi101_chunk_001_count, chi101_chunk_002_count, chi101_chunk_003_count, chi101_chunk_004_count, chi101_chunk_005_count, chi101_chunk_006_count, chi101_chunk_007_count, chi101_chunk_008_count, chi101_chunk_009_count, chi101_chunk_010_count, chi101_chunk_011_count, chi101_chunk_012_count, chi101_chunk_013_count, chi101_chunk_014_count, chi101_chunk_015_count, chi101_chunk_016_count, chi101_chunk_017_count, chi101_chunk_018_count, chi101_chunk_019_count, chi101_chunk_020_count, chi101_chunk_021_count, chi101_chunk_022_count, chi101_chunk_023_count, chi101_chunk_024_count, chi101_chunk_025_count, chi101_chunk_026_count, chi101_chunk_027_count, chi101_chunk_028_count, chi101_chunk_029_count, chi101_chunk_030_count, chi101_chunk_031_count, chi101_chunk_032_count, chi101_chunk_033_count, chi101_chunk_034_count, chi101_chunk_035_count, chi101_chunk_036_count, chi101_chunk_037_count, chi101_chunk_038_count, chi101_chunk_039_count, chi101_chunk_040_count, chi101_chunk_041_count, chi101_chunk_042_count, chi101_chunk_043_count, chi101_chunk_044_count, chi101_chunk_045_count, chi101_chunk_046_count, chi101_chunk_047_count, chi101_chunk_048_count, chi101_chunk_049_count, chi101_chunk_050_count, chi101_chunk_051_count, chi101_chunk_052_count, chi101_chunk_053_count, chi101_chunk_054_count, chi101_chunk_055_count, chi101_chunk_056_count, chi101_chunk_057_count, chi101_chunk_058_count, chi101_chunk_059_count, chi101_chunk_060_count, chi101_chunk_061_count, chi101_chunk_062_count, chi101_chunk_063_count, chi101_chunk_064_count, chi101_chunk_065_count, chi101_chunk_066_count, chi101_chunk_067_count, chi101_chunk_068_count, chi101_chunk_069_count, chi101_chunk_070_count, chi101_chunk_071_count, chi101_chunk_072_count, chi101_chunk_073_count, chi101_chunk_074_count, chi101_chunk_075_count, chi101_chunk_076_count, chi101_chunk_077_count, chi101_chunk_078_count, chi101_chunk_079_count, chi101_chunk_080_count, chi101_chunk_081_count, chi101_chunk_082_count, chi101_chunk_083_count, chi101_chunk_084_count, chi101_chunk_085_count, chi101_chunk_086_count, chi101_chunk_087_count, chi101_chunk_088_count, chi101_chunk_089_count, chi101_chunk_090_count, chi101_chunk_091_count, chi101_chunk_092_count, chi101_chunk_093_count, chi101_chunk_094_count, chi101_chunk_095_count, chi101_chunk_096_count, chi101_chunk_097_count, chi101_chunk_098_count, chi101_chunk_099_count, chi101_chunk_100_count, chi101_chunk_101_count, chi101_chunk_102_count, chi101_chunk_103_count, chi101_chunk_104_count, chi101_chunk_105_count, chi101_chunk_106_count, chi101_chunk_107_count, chi101_chunk_108_count, chi101_chunk_109_count, chi101_chunk_110_count, chi101_chunk_111_count, chi101_chunk_112_count, chi101_chunk_113_count, chi101_chunk_114_count, chi101_chunk_115_count, chi101_chunk_116_count, chi101_chunk_117_count, chi101_chunk_118_count, chi101_chunk_119_count, chi101_chunk_120_count, chi101_chunk_121_count, chi101_chunk_122_count, chi101_chunk_123_count, chi101_chunk_124_count, chi101_chunk_125_count, chi101_chunk_126_count, chi101_chunk_127_count, chi101_chunk_128_count, chi101_chunk_129_count, chi101_chunk_130_count, chi101_chunk_131_count, chi101_chunk_132_count, chi101_chunk_133_count, chi101_chunk_134_count, chi101_chunk_135_count, chi101_chunk_136_count, chi101_chunk_137_count, chi101_chunk_138_count, chi101_chunk_139_count, chi101_chunk_140_count, chi101_chunk_141_count, chi101_chunk_142_count, chi101_chunk_143_count, chi101_chunk_144_count, chi101_chunk_145_count, chi101_chunk_146_count, chi101_chunk_147_count, chi101_chunk_148_count, chi101_chunk_149_count, chi101_chunk_150_count, chi101_chunk_151_count, chi101_chunk_152_count, chi101_chunk_153_count, chi101_chunk_154_count, chi101_chunk_155_count, chi101_chunk_156_count, chi101_chunk_157_count]
  exact ⟨6, by norm_num⟩
#print axioms chi101_small48463_simple_even_log
end
end Elkies28.K28Small48463.Simple.Prime48463Root36551
