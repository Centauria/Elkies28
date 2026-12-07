import K28DyadicProducts

/-! Chunkwise kernel certificates for the original chi110/chi101 data.
No whole-list residue computation is asked of the kernel. -/
open NumberField
open Elkies28.K28KummerWitnessData
namespace Elkies28.RamifiedTwoRepair
set_option maxRecDepth 262144
set_option maxHeartbeats 12000000

private def foldFrom (z : Pair) (xss : List (List Row)) : Pair :=
  xss.foldl (fun d xs => xs.foldl pairStep d) z

/-- Exponent checks for the 158 original chi110 chunks. -/
private theorem chi110_chunk_000_exponent :
    (chi110_chunk_000.map rowExponent).sum = 5222 := by decide +kernel
private theorem chi110_chunk_001_exponent :
    (chi110_chunk_001.map rowExponent).sum = 5216 := by decide +kernel
private theorem chi110_chunk_002_exponent :
    (chi110_chunk_002.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi110_chunk_003_exponent :
    (chi110_chunk_003.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi110_chunk_004_exponent :
    (chi110_chunk_004.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi110_chunk_005_exponent :
    (chi110_chunk_005.map rowExponent).sum = 5220 := by decide +kernel
private theorem chi110_chunk_006_exponent :
    (chi110_chunk_006.map rowExponent).sum = 5235 := by decide +kernel
private theorem chi110_chunk_007_exponent :
    (chi110_chunk_007.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi110_chunk_008_exponent :
    (chi110_chunk_008.map rowExponent).sum = 5209 := by decide +kernel
private theorem chi110_chunk_009_exponent :
    (chi110_chunk_009.map rowExponent).sum = 5211 := by decide +kernel
private theorem chi110_chunk_010_exponent :
    (chi110_chunk_010.map rowExponent).sum = 5216 := by decide +kernel
private theorem chi110_chunk_011_exponent :
    (chi110_chunk_011.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi110_chunk_012_exponent :
    (chi110_chunk_012.map rowExponent).sum = 5205 := by decide +kernel
private theorem chi110_chunk_013_exponent :
    (chi110_chunk_013.map rowExponent).sum = 5203 := by decide +kernel
private theorem chi110_chunk_014_exponent :
    (chi110_chunk_014.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi110_chunk_015_exponent :
    (chi110_chunk_015.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi110_chunk_016_exponent :
    (chi110_chunk_016.map rowExponent).sum = 5225 := by decide +kernel
private theorem chi110_chunk_017_exponent :
    (chi110_chunk_017.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi110_chunk_018_exponent :
    (chi110_chunk_018.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi110_chunk_019_exponent :
    (chi110_chunk_019.map rowExponent).sum = 5206 := by decide +kernel
private theorem chi110_chunk_020_exponent :
    (chi110_chunk_020.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi110_chunk_021_exponent :
    (chi110_chunk_021.map rowExponent).sum = 5216 := by decide +kernel
private theorem chi110_chunk_022_exponent :
    (chi110_chunk_022.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi110_chunk_023_exponent :
    (chi110_chunk_023.map rowExponent).sum = 5201 := by decide +kernel
private theorem chi110_chunk_024_exponent :
    (chi110_chunk_024.map rowExponent).sum = 5191 := by decide +kernel
private theorem chi110_chunk_025_exponent :
    (chi110_chunk_025.map rowExponent).sum = 5183 := by decide +kernel
private theorem chi110_chunk_026_exponent :
    (chi110_chunk_026.map rowExponent).sum = 5206 := by decide +kernel
private theorem chi110_chunk_027_exponent :
    (chi110_chunk_027.map rowExponent).sum = 5197 := by decide +kernel
private theorem chi110_chunk_028_exponent :
    (chi110_chunk_028.map rowExponent).sum = 5198 := by decide +kernel
private theorem chi110_chunk_029_exponent :
    (chi110_chunk_029.map rowExponent).sum = 5198 := by decide +kernel
private theorem chi110_chunk_030_exponent :
    (chi110_chunk_030.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi110_chunk_031_exponent :
    (chi110_chunk_031.map rowExponent).sum = 5214 := by decide +kernel
private theorem chi110_chunk_032_exponent :
    (chi110_chunk_032.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi110_chunk_033_exponent :
    (chi110_chunk_033.map rowExponent).sum = 5211 := by decide +kernel
private theorem chi110_chunk_034_exponent :
    (chi110_chunk_034.map rowExponent).sum = 5208 := by decide +kernel
private theorem chi110_chunk_035_exponent :
    (chi110_chunk_035.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi110_chunk_036_exponent :
    (chi110_chunk_036.map rowExponent).sum = 5216 := by decide +kernel
private theorem chi110_chunk_037_exponent :
    (chi110_chunk_037.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi110_chunk_038_exponent :
    (chi110_chunk_038.map rowExponent).sum = 5222 := by decide +kernel
private theorem chi110_chunk_039_exponent :
    (chi110_chunk_039.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi110_chunk_040_exponent :
    (chi110_chunk_040.map rowExponent).sum = 5225 := by decide +kernel
private theorem chi110_chunk_041_exponent :
    (chi110_chunk_041.map rowExponent).sum = 5228 := by decide +kernel
private theorem chi110_chunk_042_exponent :
    (chi110_chunk_042.map rowExponent).sum = 5220 := by decide +kernel
private theorem chi110_chunk_043_exponent :
    (chi110_chunk_043.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi110_chunk_044_exponent :
    (chi110_chunk_044.map rowExponent).sum = 5232 := by decide +kernel
private theorem chi110_chunk_045_exponent :
    (chi110_chunk_045.map rowExponent).sum = 5236 := by decide +kernel
private theorem chi110_chunk_046_exponent :
    (chi110_chunk_046.map rowExponent).sum = 5214 := by decide +kernel
private theorem chi110_chunk_047_exponent :
    (chi110_chunk_047.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi110_chunk_048_exponent :
    (chi110_chunk_048.map rowExponent).sum = 5225 := by decide +kernel
private theorem chi110_chunk_049_exponent :
    (chi110_chunk_049.map rowExponent).sum = 5225 := by decide +kernel
private theorem chi110_chunk_050_exponent :
    (chi110_chunk_050.map rowExponent).sum = 5212 := by decide +kernel
private theorem chi110_chunk_051_exponent :
    (chi110_chunk_051.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi110_chunk_052_exponent :
    (chi110_chunk_052.map rowExponent).sum = 5203 := by decide +kernel
private theorem chi110_chunk_053_exponent :
    (chi110_chunk_053.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi110_chunk_054_exponent :
    (chi110_chunk_054.map rowExponent).sum = 5200 := by decide +kernel
private theorem chi110_chunk_055_exponent :
    (chi110_chunk_055.map rowExponent).sum = 5206 := by decide +kernel
private theorem chi110_chunk_056_exponent :
    (chi110_chunk_056.map rowExponent).sum = 5218 := by decide +kernel
private theorem chi110_chunk_057_exponent :
    (chi110_chunk_057.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi110_chunk_058_exponent :
    (chi110_chunk_058.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi110_chunk_059_exponent :
    (chi110_chunk_059.map rowExponent).sum = 5194 := by decide +kernel
private theorem chi110_chunk_060_exponent :
    (chi110_chunk_060.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi110_chunk_061_exponent :
    (chi110_chunk_061.map rowExponent).sum = 5202 := by decide +kernel
private theorem chi110_chunk_062_exponent :
    (chi110_chunk_062.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi110_chunk_063_exponent :
    (chi110_chunk_063.map rowExponent).sum = 5193 := by decide +kernel
private theorem chi110_chunk_064_exponent :
    (chi110_chunk_064.map rowExponent).sum = 5189 := by decide +kernel
private theorem chi110_chunk_065_exponent :
    (chi110_chunk_065.map rowExponent).sum = 5191 := by decide +kernel
private theorem chi110_chunk_066_exponent :
    (chi110_chunk_066.map rowExponent).sum = 5188 := by decide +kernel
private theorem chi110_chunk_067_exponent :
    (chi110_chunk_067.map rowExponent).sum = 5194 := by decide +kernel
private theorem chi110_chunk_068_exponent :
    (chi110_chunk_068.map rowExponent).sum = 5196 := by decide +kernel
private theorem chi110_chunk_069_exponent :
    (chi110_chunk_069.map rowExponent).sum = 5209 := by decide +kernel
private theorem chi110_chunk_070_exponent :
    (chi110_chunk_070.map rowExponent).sum = 5220 := by decide +kernel
private theorem chi110_chunk_071_exponent :
    (chi110_chunk_071.map rowExponent).sum = 5190 := by decide +kernel
private theorem chi110_chunk_072_exponent :
    (chi110_chunk_072.map rowExponent).sum = 5212 := by decide +kernel
private theorem chi110_chunk_073_exponent :
    (chi110_chunk_073.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi110_chunk_074_exponent :
    (chi110_chunk_074.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi110_chunk_075_exponent :
    (chi110_chunk_075.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi110_chunk_076_exponent :
    (chi110_chunk_076.map rowExponent).sum = 5211 := by decide +kernel
private theorem chi110_chunk_077_exponent :
    (chi110_chunk_077.map rowExponent).sum = 5222 := by decide +kernel
private theorem chi110_chunk_078_exponent :
    (chi110_chunk_078.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi110_chunk_079_exponent :
    (chi110_chunk_079.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi110_chunk_080_exponent :
    (chi110_chunk_080.map rowExponent).sum = 5230 := by decide +kernel
private theorem chi110_chunk_081_exponent :
    (chi110_chunk_081.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi110_chunk_082_exponent :
    (chi110_chunk_082.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi110_chunk_083_exponent :
    (chi110_chunk_083.map rowExponent).sum = 5225 := by decide +kernel
private theorem chi110_chunk_084_exponent :
    (chi110_chunk_084.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi110_chunk_085_exponent :
    (chi110_chunk_085.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi110_chunk_086_exponent :
    (chi110_chunk_086.map rowExponent).sum = 5212 := by decide +kernel
private theorem chi110_chunk_087_exponent :
    (chi110_chunk_087.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi110_chunk_088_exponent :
    (chi110_chunk_088.map rowExponent).sum = 5228 := by decide +kernel
private theorem chi110_chunk_089_exponent :
    (chi110_chunk_089.map rowExponent).sum = 5232 := by decide +kernel
private theorem chi110_chunk_090_exponent :
    (chi110_chunk_090.map rowExponent).sum = 5232 := by decide +kernel
private theorem chi110_chunk_091_exponent :
    (chi110_chunk_091.map rowExponent).sum = 5232 := by decide +kernel
private theorem chi110_chunk_092_exponent :
    (chi110_chunk_092.map rowExponent).sum = 5242 := by decide +kernel
private theorem chi110_chunk_093_exponent :
    (chi110_chunk_093.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi110_chunk_094_exponent :
    (chi110_chunk_094.map rowExponent).sum = 5236 := by decide +kernel
private theorem chi110_chunk_095_exponent :
    (chi110_chunk_095.map rowExponent).sum = 5235 := by decide +kernel
private theorem chi110_chunk_096_exponent :
    (chi110_chunk_096.map rowExponent).sum = 5222 := by decide +kernel
private theorem chi110_chunk_097_exponent :
    (chi110_chunk_097.map rowExponent).sum = 5214 := by decide +kernel
private theorem chi110_chunk_098_exponent :
    (chi110_chunk_098.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi110_chunk_099_exponent :
    (chi110_chunk_099.map rowExponent).sum = 5232 := by decide +kernel
private theorem chi110_chunk_100_exponent :
    (chi110_chunk_100.map rowExponent).sum = 5218 := by decide +kernel
private theorem chi110_chunk_101_exponent :
    (chi110_chunk_101.map rowExponent).sum = 5220 := by decide +kernel
private theorem chi110_chunk_102_exponent :
    (chi110_chunk_102.map rowExponent).sum = 5205 := by decide +kernel
private theorem chi110_chunk_103_exponent :
    (chi110_chunk_103.map rowExponent).sum = 5209 := by decide +kernel
private theorem chi110_chunk_104_exponent :
    (chi110_chunk_104.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi110_chunk_105_exponent :
    (chi110_chunk_105.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi110_chunk_106_exponent :
    (chi110_chunk_106.map rowExponent).sum = 5220 := by decide +kernel
private theorem chi110_chunk_107_exponent :
    (chi110_chunk_107.map rowExponent).sum = 5230 := by decide +kernel
private theorem chi110_chunk_108_exponent :
    (chi110_chunk_108.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi110_chunk_109_exponent :
    (chi110_chunk_109.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi110_chunk_110_exponent :
    (chi110_chunk_110.map rowExponent).sum = 5199 := by decide +kernel
private theorem chi110_chunk_111_exponent :
    (chi110_chunk_111.map rowExponent).sum = 5230 := by decide +kernel
private theorem chi110_chunk_112_exponent :
    (chi110_chunk_112.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi110_chunk_113_exponent :
    (chi110_chunk_113.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi110_chunk_114_exponent :
    (chi110_chunk_114.map rowExponent).sum = 5232 := by decide +kernel
private theorem chi110_chunk_115_exponent :
    (chi110_chunk_115.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi110_chunk_116_exponent :
    (chi110_chunk_116.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi110_chunk_117_exponent :
    (chi110_chunk_117.map rowExponent).sum = 5205 := by decide +kernel
private theorem chi110_chunk_118_exponent :
    (chi110_chunk_118.map rowExponent).sum = 5216 := by decide +kernel
private theorem chi110_chunk_119_exponent :
    (chi110_chunk_119.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi110_chunk_120_exponent :
    (chi110_chunk_120.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi110_chunk_121_exponent :
    (chi110_chunk_121.map rowExponent).sum = 5218 := by decide +kernel
private theorem chi110_chunk_122_exponent :
    (chi110_chunk_122.map rowExponent).sum = 5214 := by decide +kernel
private theorem chi110_chunk_123_exponent :
    (chi110_chunk_123.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi110_chunk_124_exponent :
    (chi110_chunk_124.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi110_chunk_125_exponent :
    (chi110_chunk_125.map rowExponent).sum = 5231 := by decide +kernel
private theorem chi110_chunk_126_exponent :
    (chi110_chunk_126.map rowExponent).sum = 5222 := by decide +kernel
private theorem chi110_chunk_127_exponent :
    (chi110_chunk_127.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi110_chunk_128_exponent :
    (chi110_chunk_128.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi110_chunk_129_exponent :
    (chi110_chunk_129.map rowExponent).sum = 5222 := by decide +kernel
private theorem chi110_chunk_130_exponent :
    (chi110_chunk_130.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi110_chunk_131_exponent :
    (chi110_chunk_131.map rowExponent).sum = 5243 := by decide +kernel
private theorem chi110_chunk_132_exponent :
    (chi110_chunk_132.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi110_chunk_133_exponent :
    (chi110_chunk_133.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi110_chunk_134_exponent :
    (chi110_chunk_134.map rowExponent).sum = 5225 := by decide +kernel
private theorem chi110_chunk_135_exponent :
    (chi110_chunk_135.map rowExponent).sum = 5237 := by decide +kernel
private theorem chi110_chunk_136_exponent :
    (chi110_chunk_136.map rowExponent).sum = 5207 := by decide +kernel
private theorem chi110_chunk_137_exponent :
    (chi110_chunk_137.map rowExponent).sum = 5238 := by decide +kernel
private theorem chi110_chunk_138_exponent :
    (chi110_chunk_138.map rowExponent).sum = 5240 := by decide +kernel
private theorem chi110_chunk_139_exponent :
    (chi110_chunk_139.map rowExponent).sum = 5240 := by decide +kernel
private theorem chi110_chunk_140_exponent :
    (chi110_chunk_140.map rowExponent).sum = 5235 := by decide +kernel
private theorem chi110_chunk_141_exponent :
    (chi110_chunk_141.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi110_chunk_142_exponent :
    (chi110_chunk_142.map rowExponent).sum = 5230 := by decide +kernel
private theorem chi110_chunk_143_exponent :
    (chi110_chunk_143.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi110_chunk_144_exponent :
    (chi110_chunk_144.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi110_chunk_145_exponent :
    (chi110_chunk_145.map rowExponent).sum = 5229 := by decide +kernel
private theorem chi110_chunk_146_exponent :
    (chi110_chunk_146.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi110_chunk_147_exponent :
    (chi110_chunk_147.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi110_chunk_148_exponent :
    (chi110_chunk_148.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi110_chunk_149_exponent :
    (chi110_chunk_149.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi110_chunk_150_exponent :
    (chi110_chunk_150.map rowExponent).sum = 5229 := by decide +kernel
private theorem chi110_chunk_151_exponent :
    (chi110_chunk_151.map rowExponent).sum = 5212 := by decide +kernel
private theorem chi110_chunk_152_exponent :
    (chi110_chunk_152.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi110_chunk_153_exponent :
    (chi110_chunk_153.map rowExponent).sum = 5207 := by decide +kernel
private theorem chi110_chunk_154_exponent :
    (chi110_chunk_154.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi110_chunk_155_exponent :
    (chi110_chunk_155.map rowExponent).sum = 5218 := by decide +kernel
private theorem chi110_chunk_156_exponent :
    (chi110_chunk_156.map rowExponent).sum = 5212 := by decide +kernel
private theorem chi110_chunk_157_exponent :
    (chi110_chunk_157.map rowExponent).sum = 2038 := by decide +kernel
private theorem chi110_chunks_exponent :
    chunksExponent chi110_chunks = 2 * 410572 := by
  rw [chi110_chunks]
  simp only [chunksExponent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    chi110_chunk_000_exponent,
    chi110_chunk_001_exponent,
    chi110_chunk_002_exponent,
    chi110_chunk_003_exponent,
    chi110_chunk_004_exponent,
    chi110_chunk_005_exponent,
    chi110_chunk_006_exponent,
    chi110_chunk_007_exponent,
    chi110_chunk_008_exponent,
    chi110_chunk_009_exponent,
    chi110_chunk_010_exponent,
    chi110_chunk_011_exponent,
    chi110_chunk_012_exponent,
    chi110_chunk_013_exponent,
    chi110_chunk_014_exponent,
    chi110_chunk_015_exponent,
    chi110_chunk_016_exponent,
    chi110_chunk_017_exponent,
    chi110_chunk_018_exponent,
    chi110_chunk_019_exponent,
    chi110_chunk_020_exponent,
    chi110_chunk_021_exponent,
    chi110_chunk_022_exponent,
    chi110_chunk_023_exponent,
    chi110_chunk_024_exponent,
    chi110_chunk_025_exponent,
    chi110_chunk_026_exponent,
    chi110_chunk_027_exponent,
    chi110_chunk_028_exponent,
    chi110_chunk_029_exponent,
    chi110_chunk_030_exponent,
    chi110_chunk_031_exponent,
    chi110_chunk_032_exponent,
    chi110_chunk_033_exponent,
    chi110_chunk_034_exponent,
    chi110_chunk_035_exponent,
    chi110_chunk_036_exponent,
    chi110_chunk_037_exponent,
    chi110_chunk_038_exponent,
    chi110_chunk_039_exponent,
    chi110_chunk_040_exponent,
    chi110_chunk_041_exponent,
    chi110_chunk_042_exponent,
    chi110_chunk_043_exponent,
    chi110_chunk_044_exponent,
    chi110_chunk_045_exponent,
    chi110_chunk_046_exponent,
    chi110_chunk_047_exponent,
    chi110_chunk_048_exponent,
    chi110_chunk_049_exponent,
    chi110_chunk_050_exponent,
    chi110_chunk_051_exponent,
    chi110_chunk_052_exponent,
    chi110_chunk_053_exponent,
    chi110_chunk_054_exponent,
    chi110_chunk_055_exponent,
    chi110_chunk_056_exponent,
    chi110_chunk_057_exponent,
    chi110_chunk_058_exponent,
    chi110_chunk_059_exponent,
    chi110_chunk_060_exponent,
    chi110_chunk_061_exponent,
    chi110_chunk_062_exponent,
    chi110_chunk_063_exponent,
    chi110_chunk_064_exponent,
    chi110_chunk_065_exponent,
    chi110_chunk_066_exponent,
    chi110_chunk_067_exponent,
    chi110_chunk_068_exponent,
    chi110_chunk_069_exponent,
    chi110_chunk_070_exponent,
    chi110_chunk_071_exponent,
    chi110_chunk_072_exponent,
    chi110_chunk_073_exponent,
    chi110_chunk_074_exponent,
    chi110_chunk_075_exponent,
    chi110_chunk_076_exponent,
    chi110_chunk_077_exponent,
    chi110_chunk_078_exponent,
    chi110_chunk_079_exponent,
    chi110_chunk_080_exponent,
    chi110_chunk_081_exponent,
    chi110_chunk_082_exponent,
    chi110_chunk_083_exponent,
    chi110_chunk_084_exponent,
    chi110_chunk_085_exponent,
    chi110_chunk_086_exponent,
    chi110_chunk_087_exponent,
    chi110_chunk_088_exponent,
    chi110_chunk_089_exponent,
    chi110_chunk_090_exponent,
    chi110_chunk_091_exponent,
    chi110_chunk_092_exponent,
    chi110_chunk_093_exponent,
    chi110_chunk_094_exponent,
    chi110_chunk_095_exponent,
    chi110_chunk_096_exponent,
    chi110_chunk_097_exponent,
    chi110_chunk_098_exponent,
    chi110_chunk_099_exponent,
    chi110_chunk_100_exponent,
    chi110_chunk_101_exponent,
    chi110_chunk_102_exponent,
    chi110_chunk_103_exponent,
    chi110_chunk_104_exponent,
    chi110_chunk_105_exponent,
    chi110_chunk_106_exponent,
    chi110_chunk_107_exponent,
    chi110_chunk_108_exponent,
    chi110_chunk_109_exponent,
    chi110_chunk_110_exponent,
    chi110_chunk_111_exponent,
    chi110_chunk_112_exponent,
    chi110_chunk_113_exponent,
    chi110_chunk_114_exponent,
    chi110_chunk_115_exponent,
    chi110_chunk_116_exponent,
    chi110_chunk_117_exponent,
    chi110_chunk_118_exponent,
    chi110_chunk_119_exponent,
    chi110_chunk_120_exponent,
    chi110_chunk_121_exponent,
    chi110_chunk_122_exponent,
    chi110_chunk_123_exponent,
    chi110_chunk_124_exponent,
    chi110_chunk_125_exponent,
    chi110_chunk_126_exponent,
    chi110_chunk_127_exponent,
    chi110_chunk_128_exponent,
    chi110_chunk_129_exponent,
    chi110_chunk_130_exponent,
    chi110_chunk_131_exponent,
    chi110_chunk_132_exponent,
    chi110_chunk_133_exponent,
    chi110_chunk_134_exponent,
    chi110_chunk_135_exponent,
    chi110_chunk_136_exponent,
    chi110_chunk_137_exponent,
    chi110_chunk_138_exponent,
    chi110_chunk_139_exponent,
    chi110_chunk_140_exponent,
    chi110_chunk_141_exponent,
    chi110_chunk_142_exponent,
    chi110_chunk_143_exponent,
    chi110_chunk_144_exponent,
    chi110_chunk_145_exponent,
    chi110_chunk_146_exponent,
    chi110_chunk_147_exponent,
    chi110_chunk_148_exponent,
    chi110_chunk_149_exponent,
    chi110_chunk_150_exponent,
    chi110_chunk_151_exponent,
    chi110_chunk_152_exponent,
    chi110_chunk_153_exponent,
    chi110_chunk_154_exponent,
    chi110_chunk_155_exponent,
    chi110_chunk_156_exponent,
    chi110_chunk_157_exponent]
  decide

/-- Each tail step checks one 256-row chunk from an explicit small state. -/
private theorem chi110_tail_158 :
    foldFrom (1, 4) [] = (1, 4) := rfl
private theorem chi110_tail_157 :
    foldFrom (7, 7) [chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_157.foldl pairStep (7, 7) = (1, 4) by decide +kernel]
  exact chi110_tail_158
private theorem chi110_tail_156 :
    foldFrom (5, 4) [chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_156.foldl pairStep (5, 4) = (7, 7) by decide +kernel]
  exact chi110_tail_157
private theorem chi110_tail_155 :
    foldFrom (5, 0) [chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_155.foldl pairStep (5, 0) = (5, 4) by decide +kernel]
  exact chi110_tail_156
private theorem chi110_tail_154 :
    foldFrom (3, 3) [chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_154.foldl pairStep (3, 3) = (5, 0) by decide +kernel]
  exact chi110_tail_155
private theorem chi110_tail_153 :
    foldFrom (5, 2) [chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_153.foldl pairStep (5, 2) = (3, 3) by decide +kernel]
  exact chi110_tail_154
private theorem chi110_tail_152 :
    foldFrom (7, 2) [chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_152.foldl pairStep (7, 2) = (5, 2) by decide +kernel]
  exact chi110_tail_153
private theorem chi110_tail_151 :
    foldFrom (3, 0) [chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_151.foldl pairStep (3, 0) = (7, 2) by decide +kernel]
  exact chi110_tail_152
private theorem chi110_tail_150 :
    foldFrom (3, 7) [chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_150.foldl pairStep (3, 7) = (3, 0) by decide +kernel]
  exact chi110_tail_151
private theorem chi110_tail_149 :
    foldFrom (7, 5) [chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_149.foldl pairStep (7, 5) = (3, 7) by decide +kernel]
  exact chi110_tail_150
private theorem chi110_tail_148 :
    foldFrom (7, 1) [chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_148.foldl pairStep (7, 1) = (7, 5) by decide +kernel]
  exact chi110_tail_149
private theorem chi110_tail_147 :
    foldFrom (7, 0) [chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_147.foldl pairStep (7, 0) = (7, 1) by decide +kernel]
  exact chi110_tail_148
private theorem chi110_tail_146 :
    foldFrom (3, 6) [chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_146.foldl pairStep (3, 6) = (7, 0) by decide +kernel]
  exact chi110_tail_147
private theorem chi110_tail_145 :
    foldFrom (7, 5) [chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_145.foldl pairStep (7, 5) = (3, 6) by decide +kernel]
  exact chi110_tail_146
private theorem chi110_tail_144 :
    foldFrom (1, 6) [chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_144.foldl pairStep (1, 6) = (7, 5) by decide +kernel]
  exact chi110_tail_145
private theorem chi110_tail_143 :
    foldFrom (1, 4) [chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_143.foldl pairStep (1, 4) = (1, 6) by decide +kernel]
  exact chi110_tail_144
private theorem chi110_tail_142 :
    foldFrom (5, 1) [chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_142.foldl pairStep (5, 1) = (1, 4) by decide +kernel]
  exact chi110_tail_143
private theorem chi110_tail_141 :
    foldFrom (1, 1) [chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_141.foldl pairStep (1, 1) = (5, 1) by decide +kernel]
  exact chi110_tail_142
private theorem chi110_tail_140 :
    foldFrom (5, 0) [chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_140.foldl pairStep (5, 0) = (1, 1) by decide +kernel]
  exact chi110_tail_141
private theorem chi110_tail_139 :
    foldFrom (1, 1) [chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_139.foldl pairStep (1, 1) = (5, 0) by decide +kernel]
  exact chi110_tail_140
private theorem chi110_tail_138 :
    foldFrom (3, 5) [chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_138.foldl pairStep (3, 5) = (1, 1) by decide +kernel]
  exact chi110_tail_139
private theorem chi110_tail_137 :
    foldFrom (1, 0) [chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_137.foldl pairStep (1, 0) = (3, 5) by decide +kernel]
  exact chi110_tail_138
private theorem chi110_tail_136 :
    foldFrom (7, 1) [chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_136.foldl pairStep (7, 1) = (1, 0) by decide +kernel]
  exact chi110_tail_137
private theorem chi110_tail_135 :
    foldFrom (3, 5) [chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_135.foldl pairStep (3, 5) = (7, 1) by decide +kernel]
  exact chi110_tail_136
private theorem chi110_tail_134 :
    foldFrom (7, 2) [chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_134.foldl pairStep (7, 2) = (3, 5) by decide +kernel]
  exact chi110_tail_135
private theorem chi110_tail_133 :
    foldFrom (3, 1) [chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_133.foldl pairStep (3, 1) = (7, 2) by decide +kernel]
  exact chi110_tail_134
private theorem chi110_tail_132 :
    foldFrom (1, 0) [chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_132.foldl pairStep (1, 0) = (3, 1) by decide +kernel]
  exact chi110_tail_133
private theorem chi110_tail_131 :
    foldFrom (3, 0) [chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_131.foldl pairStep (3, 0) = (1, 0) by decide +kernel]
  exact chi110_tail_132
private theorem chi110_tail_130 :
    foldFrom (5, 5) [chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_130.foldl pairStep (5, 5) = (3, 0) by decide +kernel]
  exact chi110_tail_131
private theorem chi110_tail_129 :
    foldFrom (3, 6) [chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_129.foldl pairStep (3, 6) = (5, 5) by decide +kernel]
  exact chi110_tail_130
private theorem chi110_tail_128 :
    foldFrom (5, 1) [chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_128.foldl pairStep (5, 1) = (3, 6) by decide +kernel]
  exact chi110_tail_129
private theorem chi110_tail_127 :
    foldFrom (5, 5) [chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_127.foldl pairStep (5, 5) = (5, 1) by decide +kernel]
  exact chi110_tail_128
private theorem chi110_tail_126 :
    foldFrom (1, 2) [chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_126.foldl pairStep (1, 2) = (5, 5) by decide +kernel]
  exact chi110_tail_127
private theorem chi110_tail_125 :
    foldFrom (7, 5) [chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_125.foldl pairStep (7, 5) = (1, 2) by decide +kernel]
  exact chi110_tail_126
private theorem chi110_tail_124 :
    foldFrom (5, 3) [chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_124.foldl pairStep (5, 3) = (7, 5) by decide +kernel]
  exact chi110_tail_125
private theorem chi110_tail_123 :
    foldFrom (7, 4) [chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_123.foldl pairStep (7, 4) = (5, 3) by decide +kernel]
  exact chi110_tail_124
private theorem chi110_tail_122 :
    foldFrom (3, 6) [chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_122.foldl pairStep (3, 6) = (7, 4) by decide +kernel]
  exact chi110_tail_123
private theorem chi110_tail_121 :
    foldFrom (7, 2) [chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_121.foldl pairStep (7, 2) = (3, 6) by decide +kernel]
  exact chi110_tail_122
private theorem chi110_tail_120 :
    foldFrom (7, 2) [chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_120.foldl pairStep (7, 2) = (7, 2) by decide +kernel]
  exact chi110_tail_121
private theorem chi110_tail_119 :
    foldFrom (5, 7) [chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_119.foldl pairStep (5, 7) = (7, 2) by decide +kernel]
  exact chi110_tail_120
private theorem chi110_tail_118 :
    foldFrom (7, 7) [chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_118.foldl pairStep (7, 7) = (5, 7) by decide +kernel]
  exact chi110_tail_119
private theorem chi110_tail_117 :
    foldFrom (5, 2) [chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_117.foldl pairStep (5, 2) = (7, 7) by decide +kernel]
  exact chi110_tail_118
private theorem chi110_tail_116 :
    foldFrom (7, 7) [chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_116.foldl pairStep (7, 7) = (5, 2) by decide +kernel]
  exact chi110_tail_117
private theorem chi110_tail_115 :
    foldFrom (7, 0) [chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_115.foldl pairStep (7, 0) = (7, 7) by decide +kernel]
  exact chi110_tail_116
private theorem chi110_tail_114 :
    foldFrom (7, 6) [chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_114.foldl pairStep (7, 6) = (7, 0) by decide +kernel]
  exact chi110_tail_115
private theorem chi110_tail_113 :
    foldFrom (5, 4) [chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_113.foldl pairStep (5, 4) = (7, 6) by decide +kernel]
  exact chi110_tail_114
private theorem chi110_tail_112 :
    foldFrom (5, 4) [chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_112.foldl pairStep (5, 4) = (5, 4) by decide +kernel]
  exact chi110_tail_113
private theorem chi110_tail_111 :
    foldFrom (7, 1) [chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_111.foldl pairStep (7, 1) = (5, 4) by decide +kernel]
  exact chi110_tail_112
private theorem chi110_tail_110 :
    foldFrom (7, 0) [chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_110.foldl pairStep (7, 0) = (7, 1) by decide +kernel]
  exact chi110_tail_111
private theorem chi110_tail_109 :
    foldFrom (3, 3) [chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_109.foldl pairStep (3, 3) = (7, 0) by decide +kernel]
  exact chi110_tail_110
private theorem chi110_tail_108 :
    foldFrom (3, 3) [chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_108.foldl pairStep (3, 3) = (3, 3) by decide +kernel]
  exact chi110_tail_109
private theorem chi110_tail_107 :
    foldFrom (3, 1) [chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_107.foldl pairStep (3, 1) = (3, 3) by decide +kernel]
  exact chi110_tail_108
private theorem chi110_tail_106 :
    foldFrom (1, 2) [chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_106.foldl pairStep (1, 2) = (3, 1) by decide +kernel]
  exact chi110_tail_107
private theorem chi110_tail_105 :
    foldFrom (7, 5) [chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_105.foldl pairStep (7, 5) = (1, 2) by decide +kernel]
  exact chi110_tail_106
private theorem chi110_tail_104 :
    foldFrom (1, 6) [chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_104.foldl pairStep (1, 6) = (7, 5) by decide +kernel]
  exact chi110_tail_105
private theorem chi110_tail_103 :
    foldFrom (7, 4) [chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_103.foldl pairStep (7, 4) = (1, 6) by decide +kernel]
  exact chi110_tail_104
private theorem chi110_tail_102 :
    foldFrom (3, 0) [chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_102.foldl pairStep (3, 0) = (7, 4) by decide +kernel]
  exact chi110_tail_103
private theorem chi110_tail_101 :
    foldFrom (7, 1) [chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_101.foldl pairStep (7, 1) = (3, 0) by decide +kernel]
  exact chi110_tail_102
private theorem chi110_tail_100 :
    foldFrom (1, 0) [chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_100.foldl pairStep (1, 0) = (7, 1) by decide +kernel]
  exact chi110_tail_101
private theorem chi110_tail_099 :
    foldFrom (7, 2) [chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_099.foldl pairStep (7, 2) = (1, 0) by decide +kernel]
  exact chi110_tail_100
private theorem chi110_tail_098 :
    foldFrom (3, 1) [chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_098.foldl pairStep (3, 1) = (7, 2) by decide +kernel]
  exact chi110_tail_099
private theorem chi110_tail_097 :
    foldFrom (1, 7) [chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_097.foldl pairStep (1, 7) = (3, 1) by decide +kernel]
  exact chi110_tail_098
private theorem chi110_tail_096 :
    foldFrom (7, 2) [chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_096.foldl pairStep (7, 2) = (1, 7) by decide +kernel]
  exact chi110_tail_097
private theorem chi110_tail_095 :
    foldFrom (1, 3) [chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_095.foldl pairStep (1, 3) = (7, 2) by decide +kernel]
  exact chi110_tail_096
private theorem chi110_tail_094 :
    foldFrom (3, 2) [chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_094.foldl pairStep (3, 2) = (1, 3) by decide +kernel]
  exact chi110_tail_095
private theorem chi110_tail_093 :
    foldFrom (7, 5) [chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_093.foldl pairStep (7, 5) = (3, 2) by decide +kernel]
  exact chi110_tail_094
private theorem chi110_tail_092 :
    foldFrom (1, 7) [chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_092.foldl pairStep (1, 7) = (7, 5) by decide +kernel]
  exact chi110_tail_093
private theorem chi110_tail_091 :
    foldFrom (7, 1) [chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_091.foldl pairStep (7, 1) = (1, 7) by decide +kernel]
  exact chi110_tail_092
private theorem chi110_tail_090 :
    foldFrom (3, 5) [chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_090.foldl pairStep (3, 5) = (7, 1) by decide +kernel]
  exact chi110_tail_091
private theorem chi110_tail_089 :
    foldFrom (5, 0) [chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_089.foldl pairStep (5, 0) = (3, 5) by decide +kernel]
  exact chi110_tail_090
private theorem chi110_tail_088 :
    foldFrom (1, 3) [chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_088.foldl pairStep (1, 3) = (5, 0) by decide +kernel]
  exact chi110_tail_089
private theorem chi110_tail_087 :
    foldFrom (3, 1) [chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_087.foldl pairStep (3, 1) = (1, 3) by decide +kernel]
  exact chi110_tail_088
private theorem chi110_tail_086 :
    foldFrom (1, 3) [chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_086.foldl pairStep (1, 3) = (3, 1) by decide +kernel]
  exact chi110_tail_087
private theorem chi110_tail_085 :
    foldFrom (7, 7) [chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_085.foldl pairStep (7, 7) = (1, 3) by decide +kernel]
  exact chi110_tail_086
private theorem chi110_tail_084 :
    foldFrom (3, 0) [chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_084.foldl pairStep (3, 0) = (7, 7) by decide +kernel]
  exact chi110_tail_085
private theorem chi110_tail_083 :
    foldFrom (5, 4) [chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_083.foldl pairStep (5, 4) = (3, 0) by decide +kernel]
  exact chi110_tail_084
private theorem chi110_tail_082 :
    foldFrom (3, 4) [chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_082.foldl pairStep (3, 4) = (5, 4) by decide +kernel]
  exact chi110_tail_083
private theorem chi110_tail_081 :
    foldFrom (5, 3) [chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_081.foldl pairStep (5, 3) = (3, 4) by decide +kernel]
  exact chi110_tail_082
private theorem chi110_tail_080 :
    foldFrom (5, 1) [chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_080.foldl pairStep (5, 1) = (5, 3) by decide +kernel]
  exact chi110_tail_081
private theorem chi110_tail_079 :
    foldFrom (1, 0) [chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_079.foldl pairStep (1, 0) = (5, 1) by decide +kernel]
  exact chi110_tail_080
private theorem chi110_tail_078 :
    foldFrom (3, 0) [chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_078.foldl pairStep (3, 0) = (1, 0) by decide +kernel]
  exact chi110_tail_079
private theorem chi110_tail_077 :
    foldFrom (1, 5) [chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_077.foldl pairStep (1, 5) = (3, 0) by decide +kernel]
  exact chi110_tail_078
private theorem chi110_tail_076 :
    foldFrom (3, 7) [chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_076.foldl pairStep (3, 7) = (1, 5) by decide +kernel]
  exact chi110_tail_077
private theorem chi110_tail_075 :
    foldFrom (7, 1) [chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_075.foldl pairStep (7, 1) = (3, 7) by decide +kernel]
  exact chi110_tail_076
private theorem chi110_tail_074 :
    foldFrom (7, 4) [chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_074.foldl pairStep (7, 4) = (7, 1) by decide +kernel]
  exact chi110_tail_075
private theorem chi110_tail_073 :
    foldFrom (3, 3) [chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_073.foldl pairStep (3, 3) = (7, 4) by decide +kernel]
  exact chi110_tail_074
private theorem chi110_tail_072 :
    foldFrom (7, 2) [chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_072.foldl pairStep (7, 2) = (3, 3) by decide +kernel]
  exact chi110_tail_073
private theorem chi110_tail_071 :
    foldFrom (1, 1) [chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_071.foldl pairStep (1, 1) = (7, 2) by decide +kernel]
  exact chi110_tail_072
private theorem chi110_tail_070 :
    foldFrom (7, 1) [chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_070.foldl pairStep (7, 1) = (1, 1) by decide +kernel]
  exact chi110_tail_071
private theorem chi110_tail_069 :
    foldFrom (5, 6) [chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_069.foldl pairStep (5, 6) = (7, 1) by decide +kernel]
  exact chi110_tail_070
private theorem chi110_tail_068 :
    foldFrom (1, 6) [chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_068.foldl pairStep (1, 6) = (5, 6) by decide +kernel]
  exact chi110_tail_069
private theorem chi110_tail_067 :
    foldFrom (3, 5) [chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_067.foldl pairStep (3, 5) = (1, 6) by decide +kernel]
  exact chi110_tail_068
private theorem chi110_tail_066 :
    foldFrom (1, 7) [chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_066.foldl pairStep (1, 7) = (3, 5) by decide +kernel]
  exact chi110_tail_067
private theorem chi110_tail_065 :
    foldFrom (5, 0) [chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_065.foldl pairStep (5, 0) = (1, 7) by decide +kernel]
  exact chi110_tail_066
private theorem chi110_tail_064 :
    foldFrom (5, 0) [chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_064.foldl pairStep (5, 0) = (5, 0) by decide +kernel]
  exact chi110_tail_065
private theorem chi110_tail_063 :
    foldFrom (5, 5) [chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_063.foldl pairStep (5, 5) = (5, 0) by decide +kernel]
  exact chi110_tail_064
private theorem chi110_tail_062 :
    foldFrom (7, 5) [chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_062.foldl pairStep (7, 5) = (5, 5) by decide +kernel]
  exact chi110_tail_063
private theorem chi110_tail_061 :
    foldFrom (5, 7) [chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_061.foldl pairStep (5, 7) = (7, 5) by decide +kernel]
  exact chi110_tail_062
private theorem chi110_tail_060 :
    foldFrom (3, 0) [chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_060.foldl pairStep (3, 0) = (5, 7) by decide +kernel]
  exact chi110_tail_061
private theorem chi110_tail_059 :
    foldFrom (7, 2) [chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_059.foldl pairStep (7, 2) = (3, 0) by decide +kernel]
  exact chi110_tail_060
private theorem chi110_tail_058 :
    foldFrom (5, 3) [chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_058.foldl pairStep (5, 3) = (7, 2) by decide +kernel]
  exact chi110_tail_059
private theorem chi110_tail_057 :
    foldFrom (3, 0) [chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_057.foldl pairStep (3, 0) = (5, 3) by decide +kernel]
  exact chi110_tail_058
private theorem chi110_tail_056 :
    foldFrom (7, 4) [chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_056.foldl pairStep (7, 4) = (3, 0) by decide +kernel]
  exact chi110_tail_057
private theorem chi110_tail_055 :
    foldFrom (7, 1) [chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_055.foldl pairStep (7, 1) = (7, 4) by decide +kernel]
  exact chi110_tail_056
private theorem chi110_tail_054 :
    foldFrom (7, 5) [chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_054.foldl pairStep (7, 5) = (7, 1) by decide +kernel]
  exact chi110_tail_055
private theorem chi110_tail_053 :
    foldFrom (5, 7) [chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_053.foldl pairStep (5, 7) = (7, 5) by decide +kernel]
  exact chi110_tail_054
private theorem chi110_tail_052 :
    foldFrom (1, 1) [chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_052.foldl pairStep (1, 1) = (5, 7) by decide +kernel]
  exact chi110_tail_053
private theorem chi110_tail_051 :
    foldFrom (7, 0) [chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_051.foldl pairStep (7, 0) = (1, 1) by decide +kernel]
  exact chi110_tail_052
private theorem chi110_tail_050 :
    foldFrom (3, 0) [chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_050.foldl pairStep (3, 0) = (7, 0) by decide +kernel]
  exact chi110_tail_051
private theorem chi110_tail_049 :
    foldFrom (5, 0) [chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_049.foldl pairStep (5, 0) = (3, 0) by decide +kernel]
  exact chi110_tail_050
private theorem chi110_tail_048 :
    foldFrom (1, 7) [chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_048.foldl pairStep (1, 7) = (5, 0) by decide +kernel]
  exact chi110_tail_049
private theorem chi110_tail_047 :
    foldFrom (7, 6) [chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_047.foldl pairStep (7, 6) = (1, 7) by decide +kernel]
  exact chi110_tail_048
private theorem chi110_tail_046 :
    foldFrom (5, 4) [chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_046.foldl pairStep (5, 4) = (7, 6) by decide +kernel]
  exact chi110_tail_047
private theorem chi110_tail_045 :
    foldFrom (7, 1) [chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_045.foldl pairStep (7, 1) = (5, 4) by decide +kernel]
  exact chi110_tail_046
private theorem chi110_tail_044 :
    foldFrom (3, 2) [chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_044.foldl pairStep (3, 2) = (7, 1) by decide +kernel]
  exact chi110_tail_045
private theorem chi110_tail_043 :
    foldFrom (3, 3) [chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_043.foldl pairStep (3, 3) = (3, 2) by decide +kernel]
  exact chi110_tail_044
private theorem chi110_tail_042 :
    foldFrom (5, 2) [chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_042.foldl pairStep (5, 2) = (3, 3) by decide +kernel]
  exact chi110_tail_043
private theorem chi110_tail_041 :
    foldFrom (5, 3) [chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_041.foldl pairStep (5, 3) = (5, 2) by decide +kernel]
  exact chi110_tail_042
private theorem chi110_tail_040 :
    foldFrom (7, 4) [chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_040.foldl pairStep (7, 4) = (5, 3) by decide +kernel]
  exact chi110_tail_041
private theorem chi110_tail_039 :
    foldFrom (7, 5) [chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_039.foldl pairStep (7, 5) = (7, 4) by decide +kernel]
  exact chi110_tail_040
private theorem chi110_tail_038 :
    foldFrom (5, 5) [chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_038.foldl pairStep (5, 5) = (7, 5) by decide +kernel]
  exact chi110_tail_039
private theorem chi110_tail_037 :
    foldFrom (5, 0) [chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_037.foldl pairStep (5, 0) = (5, 5) by decide +kernel]
  exact chi110_tail_038
private theorem chi110_tail_036 :
    foldFrom (1, 1) [chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_036.foldl pairStep (1, 1) = (5, 0) by decide +kernel]
  exact chi110_tail_037
private theorem chi110_tail_035 :
    foldFrom (5, 0) [chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_035.foldl pairStep (5, 0) = (1, 1) by decide +kernel]
  exact chi110_tail_036
private theorem chi110_tail_034 :
    foldFrom (5, 2) [chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_034.foldl pairStep (5, 2) = (5, 0) by decide +kernel]
  exact chi110_tail_035
private theorem chi110_tail_033 :
    foldFrom (3, 3) [chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_033.foldl pairStep (3, 3) = (5, 2) by decide +kernel]
  exact chi110_tail_034
private theorem chi110_tail_032 :
    foldFrom (3, 1) [chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_032.foldl pairStep (3, 1) = (3, 3) by decide +kernel]
  exact chi110_tail_033
private theorem chi110_tail_031 :
    foldFrom (1, 2) [chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_031.foldl pairStep (1, 2) = (3, 1) by decide +kernel]
  exact chi110_tail_032
private theorem chi110_tail_030 :
    foldFrom (5, 6) [chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_030.foldl pairStep (5, 6) = (1, 2) by decide +kernel]
  exact chi110_tail_031
private theorem chi110_tail_029 :
    foldFrom (1, 6) [chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_029.foldl pairStep (1, 6) = (5, 6) by decide +kernel]
  exact chi110_tail_030
private theorem chi110_tail_028 :
    foldFrom (7, 3) [chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_028.foldl pairStep (7, 3) = (1, 6) by decide +kernel]
  exact chi110_tail_029
private theorem chi110_tail_027 :
    foldFrom (3, 3) [chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_027.foldl pairStep (3, 3) = (7, 3) by decide +kernel]
  exact chi110_tail_028
private theorem chi110_tail_026 :
    foldFrom (1, 0) [chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_026.foldl pairStep (1, 0) = (3, 3) by decide +kernel]
  exact chi110_tail_027
private theorem chi110_tail_025 :
    foldFrom (5, 0) [chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_025.foldl pairStep (5, 0) = (1, 0) by decide +kernel]
  exact chi110_tail_026
private theorem chi110_tail_024 :
    foldFrom (7, 7) [chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_024.foldl pairStep (7, 7) = (5, 0) by decide +kernel]
  exact chi110_tail_025
private theorem chi110_tail_023 :
    foldFrom (3, 6) [chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_023.foldl pairStep (3, 6) = (7, 7) by decide +kernel]
  exact chi110_tail_024
private theorem chi110_tail_022 :
    foldFrom (3, 4) [chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_022.foldl pairStep (3, 4) = (3, 6) by decide +kernel]
  exact chi110_tail_023
private theorem chi110_tail_021 :
    foldFrom (1, 5) [chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_021.foldl pairStep (1, 5) = (3, 4) by decide +kernel]
  exact chi110_tail_022
private theorem chi110_tail_020 :
    foldFrom (3, 6) [chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_020.foldl pairStep (3, 6) = (1, 5) by decide +kernel]
  exact chi110_tail_021
private theorem chi110_tail_019 :
    foldFrom (7, 3) [chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_019.foldl pairStep (7, 3) = (3, 6) by decide +kernel]
  exact chi110_tail_020
private theorem chi110_tail_018 :
    foldFrom (1, 6) [chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_018.foldl pairStep (1, 6) = (7, 3) by decide +kernel]
  exact chi110_tail_019
private theorem chi110_tail_017 :
    foldFrom (3, 3) [chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_017.foldl pairStep (3, 3) = (1, 6) by decide +kernel]
  exact chi110_tail_018
private theorem chi110_tail_016 :
    foldFrom (3, 7) [chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_016.foldl pairStep (3, 7) = (3, 3) by decide +kernel]
  exact chi110_tail_017
private theorem chi110_tail_015 :
    foldFrom (7, 7) [chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_015.foldl pairStep (7, 7) = (3, 7) by decide +kernel]
  exact chi110_tail_016
private theorem chi110_tail_014 :
    foldFrom (3, 7) [chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_014.foldl pairStep (3, 7) = (7, 7) by decide +kernel]
  exact chi110_tail_015
private theorem chi110_tail_013 :
    foldFrom (7, 0) [chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_013.foldl pairStep (7, 0) = (3, 7) by decide +kernel]
  exact chi110_tail_014
private theorem chi110_tail_012 :
    foldFrom (1, 5) [chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_012.foldl pairStep (1, 5) = (7, 0) by decide +kernel]
  exact chi110_tail_013
private theorem chi110_tail_011 :
    foldFrom (3, 5) [chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_011.foldl pairStep (3, 5) = (1, 5) by decide +kernel]
  exact chi110_tail_012
private theorem chi110_tail_010 :
    foldFrom (5, 7) [chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_010.foldl pairStep (5, 7) = (3, 5) by decide +kernel]
  exact chi110_tail_011
private theorem chi110_tail_009 :
    foldFrom (7, 2) [chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_009.foldl pairStep (7, 2) = (5, 7) by decide +kernel]
  exact chi110_tail_010
private theorem chi110_tail_008 :
    foldFrom (1, 6) [chi110_chunk_008, chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_008.foldl pairStep (1, 6) = (7, 2) by decide +kernel]
  exact chi110_tail_009
private theorem chi110_tail_007 :
    foldFrom (7, 0) [chi110_chunk_007, chi110_chunk_008, chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_007.foldl pairStep (7, 0) = (1, 6) by decide +kernel]
  exact chi110_tail_008
private theorem chi110_tail_006 :
    foldFrom (5, 5) [chi110_chunk_006, chi110_chunk_007, chi110_chunk_008, chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_006.foldl pairStep (5, 5) = (7, 0) by decide +kernel]
  exact chi110_tail_007
private theorem chi110_tail_005 :
    foldFrom (7, 6) [chi110_chunk_005, chi110_chunk_006, chi110_chunk_007, chi110_chunk_008, chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_005.foldl pairStep (7, 6) = (5, 5) by decide +kernel]
  exact chi110_tail_006
private theorem chi110_tail_004 :
    foldFrom (1, 0) [chi110_chunk_004, chi110_chunk_005, chi110_chunk_006, chi110_chunk_007, chi110_chunk_008, chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_004.foldl pairStep (1, 0) = (7, 6) by decide +kernel]
  exact chi110_tail_005
private theorem chi110_tail_003 :
    foldFrom (7, 2) [chi110_chunk_003, chi110_chunk_004, chi110_chunk_005, chi110_chunk_006, chi110_chunk_007, chi110_chunk_008, chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_003.foldl pairStep (7, 2) = (1, 0) by decide +kernel]
  exact chi110_tail_004
private theorem chi110_tail_002 :
    foldFrom (7, 6) [chi110_chunk_002, chi110_chunk_003, chi110_chunk_004, chi110_chunk_005, chi110_chunk_006, chi110_chunk_007, chi110_chunk_008, chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_002.foldl pairStep (7, 6) = (7, 2) by decide +kernel]
  exact chi110_tail_003
private theorem chi110_tail_001 :
    foldFrom (1, 4) [chi110_chunk_001, chi110_chunk_002, chi110_chunk_003, chi110_chunk_004, chi110_chunk_005, chi110_chunk_006, chi110_chunk_007, chi110_chunk_008, chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_001.foldl pairStep (1, 4) = (7, 6) by decide +kernel]
  exact chi110_tail_002
private theorem chi110_tail_000 :
    foldFrom (1, 0) [chi110_chunk_000, chi110_chunk_001, chi110_chunk_002, chi110_chunk_003, chi110_chunk_004, chi110_chunk_005, chi110_chunk_006, chi110_chunk_007, chi110_chunk_008, chi110_chunk_009, chi110_chunk_010, chi110_chunk_011, chi110_chunk_012, chi110_chunk_013, chi110_chunk_014, chi110_chunk_015, chi110_chunk_016, chi110_chunk_017, chi110_chunk_018, chi110_chunk_019, chi110_chunk_020, chi110_chunk_021, chi110_chunk_022, chi110_chunk_023, chi110_chunk_024, chi110_chunk_025, chi110_chunk_026, chi110_chunk_027, chi110_chunk_028, chi110_chunk_029, chi110_chunk_030, chi110_chunk_031, chi110_chunk_032, chi110_chunk_033, chi110_chunk_034, chi110_chunk_035, chi110_chunk_036, chi110_chunk_037, chi110_chunk_038, chi110_chunk_039, chi110_chunk_040, chi110_chunk_041, chi110_chunk_042, chi110_chunk_043, chi110_chunk_044, chi110_chunk_045, chi110_chunk_046, chi110_chunk_047, chi110_chunk_048, chi110_chunk_049, chi110_chunk_050, chi110_chunk_051, chi110_chunk_052, chi110_chunk_053, chi110_chunk_054, chi110_chunk_055, chi110_chunk_056, chi110_chunk_057, chi110_chunk_058, chi110_chunk_059, chi110_chunk_060, chi110_chunk_061, chi110_chunk_062, chi110_chunk_063, chi110_chunk_064, chi110_chunk_065, chi110_chunk_066, chi110_chunk_067, chi110_chunk_068, chi110_chunk_069, chi110_chunk_070, chi110_chunk_071, chi110_chunk_072, chi110_chunk_073, chi110_chunk_074, chi110_chunk_075, chi110_chunk_076, chi110_chunk_077, chi110_chunk_078, chi110_chunk_079, chi110_chunk_080, chi110_chunk_081, chi110_chunk_082, chi110_chunk_083, chi110_chunk_084, chi110_chunk_085, chi110_chunk_086, chi110_chunk_087, chi110_chunk_088, chi110_chunk_089, chi110_chunk_090, chi110_chunk_091, chi110_chunk_092, chi110_chunk_093, chi110_chunk_094, chi110_chunk_095, chi110_chunk_096, chi110_chunk_097, chi110_chunk_098, chi110_chunk_099, chi110_chunk_100, chi110_chunk_101, chi110_chunk_102, chi110_chunk_103, chi110_chunk_104, chi110_chunk_105, chi110_chunk_106, chi110_chunk_107, chi110_chunk_108, chi110_chunk_109, chi110_chunk_110, chi110_chunk_111, chi110_chunk_112, chi110_chunk_113, chi110_chunk_114, chi110_chunk_115, chi110_chunk_116, chi110_chunk_117, chi110_chunk_118, chi110_chunk_119, chi110_chunk_120, chi110_chunk_121, chi110_chunk_122, chi110_chunk_123, chi110_chunk_124, chi110_chunk_125, chi110_chunk_126, chi110_chunk_127, chi110_chunk_128, chi110_chunk_129, chi110_chunk_130, chi110_chunk_131, chi110_chunk_132, chi110_chunk_133, chi110_chunk_134, chi110_chunk_135, chi110_chunk_136, chi110_chunk_137, chi110_chunk_138, chi110_chunk_139, chi110_chunk_140, chi110_chunk_141, chi110_chunk_142, chi110_chunk_143, chi110_chunk_144, chi110_chunk_145, chi110_chunk_146, chi110_chunk_147, chi110_chunk_148, chi110_chunk_149, chi110_chunk_150, chi110_chunk_151, chi110_chunk_152, chi110_chunk_153, chi110_chunk_154, chi110_chunk_155, chi110_chunk_156, chi110_chunk_157] = (1, 4) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi110_chunk_000.foldl pairStep (1, 0) = (1, 4) by decide +kernel]
  exact chi110_tail_001
private theorem chi110_chunks_pair :
    chunksPair chi110_chunks = (1, 4) := by
  change foldFrom (1, 0) chi110_chunks = (1, 4)
  rw [chi110_chunks]
  exact chi110_tail_000

theorem chi110_ramifiedTwo_isSquare :
    IsSquare (algebraMap K28Cubic.K (New.LocField ramifiedTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K chi110_integral)) := by
  apply square_ramified_of_residue chi110_data 410572 2
  · rw [chi110_data]
    decide +kernel
  · rw [chi110_data, exponent_flatten]
    exact chi110_chunks_exponent
  · rw [chi110_data, pairProduct_flatten]
    exact chi110_chunks_pair

#print sig chi110_ramifiedTwo_isSquare
#print axioms chi110_ramifiedTwo_isSquare

/-- Exponent checks for the 158 original chi101 chunks. -/
private theorem chi101_chunk_000_exponent :
    (chi101_chunk_000.map rowExponent).sum = 5207 := by decide +kernel
private theorem chi101_chunk_001_exponent :
    (chi101_chunk_001.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi101_chunk_002_exponent :
    (chi101_chunk_002.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi101_chunk_003_exponent :
    (chi101_chunk_003.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi101_chunk_004_exponent :
    (chi101_chunk_004.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi101_chunk_005_exponent :
    (chi101_chunk_005.map rowExponent).sum = 5232 := by decide +kernel
private theorem chi101_chunk_006_exponent :
    (chi101_chunk_006.map rowExponent).sum = 5241 := by decide +kernel
private theorem chi101_chunk_007_exponent :
    (chi101_chunk_007.map rowExponent).sum = 5218 := by decide +kernel
private theorem chi101_chunk_008_exponent :
    (chi101_chunk_008.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi101_chunk_009_exponent :
    (chi101_chunk_009.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi101_chunk_010_exponent :
    (chi101_chunk_010.map rowExponent).sum = 5216 := by decide +kernel
private theorem chi101_chunk_011_exponent :
    (chi101_chunk_011.map rowExponent).sum = 5208 := by decide +kernel
private theorem chi101_chunk_012_exponent :
    (chi101_chunk_012.map rowExponent).sum = 5218 := by decide +kernel
private theorem chi101_chunk_013_exponent :
    (chi101_chunk_013.map rowExponent).sum = 5206 := by decide +kernel
private theorem chi101_chunk_014_exponent :
    (chi101_chunk_014.map rowExponent).sum = 5220 := by decide +kernel
private theorem chi101_chunk_015_exponent :
    (chi101_chunk_015.map rowExponent).sum = 5212 := by decide +kernel
private theorem chi101_chunk_016_exponent :
    (chi101_chunk_016.map rowExponent).sum = 5225 := by decide +kernel
private theorem chi101_chunk_017_exponent :
    (chi101_chunk_017.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi101_chunk_018_exponent :
    (chi101_chunk_018.map rowExponent).sum = 5194 := by decide +kernel
private theorem chi101_chunk_019_exponent :
    (chi101_chunk_019.map rowExponent).sum = 5207 := by decide +kernel
private theorem chi101_chunk_020_exponent :
    (chi101_chunk_020.map rowExponent).sum = 5206 := by decide +kernel
private theorem chi101_chunk_021_exponent :
    (chi101_chunk_021.map rowExponent).sum = 5208 := by decide +kernel
private theorem chi101_chunk_022_exponent :
    (chi101_chunk_022.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi101_chunk_023_exponent :
    (chi101_chunk_023.map rowExponent).sum = 5202 := by decide +kernel
private theorem chi101_chunk_024_exponent :
    (chi101_chunk_024.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi101_chunk_025_exponent :
    (chi101_chunk_025.map rowExponent).sum = 5186 := by decide +kernel
private theorem chi101_chunk_026_exponent :
    (chi101_chunk_026.map rowExponent).sum = 5210 := by decide +kernel
private theorem chi101_chunk_027_exponent :
    (chi101_chunk_027.map rowExponent).sum = 5197 := by decide +kernel
private theorem chi101_chunk_028_exponent :
    (chi101_chunk_028.map rowExponent).sum = 5194 := by decide +kernel
private theorem chi101_chunk_029_exponent :
    (chi101_chunk_029.map rowExponent).sum = 5194 := by decide +kernel
private theorem chi101_chunk_030_exponent :
    (chi101_chunk_030.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi101_chunk_031_exponent :
    (chi101_chunk_031.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi101_chunk_032_exponent :
    (chi101_chunk_032.map rowExponent).sum = 5198 := by decide +kernel
private theorem chi101_chunk_033_exponent :
    (chi101_chunk_033.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi101_chunk_034_exponent :
    (chi101_chunk_034.map rowExponent).sum = 5210 := by decide +kernel
private theorem chi101_chunk_035_exponent :
    (chi101_chunk_035.map rowExponent).sum = 5202 := by decide +kernel
private theorem chi101_chunk_036_exponent :
    (chi101_chunk_036.map rowExponent).sum = 5214 := by decide +kernel
private theorem chi101_chunk_037_exponent :
    (chi101_chunk_037.map rowExponent).sum = 5209 := by decide +kernel
private theorem chi101_chunk_038_exponent :
    (chi101_chunk_038.map rowExponent).sum = 5211 := by decide +kernel
private theorem chi101_chunk_039_exponent :
    (chi101_chunk_039.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi101_chunk_040_exponent :
    (chi101_chunk_040.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi101_chunk_041_exponent :
    (chi101_chunk_041.map rowExponent).sum = 5236 := by decide +kernel
private theorem chi101_chunk_042_exponent :
    (chi101_chunk_042.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi101_chunk_043_exponent :
    (chi101_chunk_043.map rowExponent).sum = 5200 := by decide +kernel
private theorem chi101_chunk_044_exponent :
    (chi101_chunk_044.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi101_chunk_045_exponent :
    (chi101_chunk_045.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi101_chunk_046_exponent :
    (chi101_chunk_046.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi101_chunk_047_exponent :
    (chi101_chunk_047.map rowExponent).sum = 5211 := by decide +kernel
private theorem chi101_chunk_048_exponent :
    (chi101_chunk_048.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi101_chunk_049_exponent :
    (chi101_chunk_049.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi101_chunk_050_exponent :
    (chi101_chunk_050.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi101_chunk_051_exponent :
    (chi101_chunk_051.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi101_chunk_052_exponent :
    (chi101_chunk_052.map rowExponent).sum = 5208 := by decide +kernel
private theorem chi101_chunk_053_exponent :
    (chi101_chunk_053.map rowExponent).sum = 5230 := by decide +kernel
private theorem chi101_chunk_054_exponent :
    (chi101_chunk_054.map rowExponent).sum = 5203 := by decide +kernel
private theorem chi101_chunk_055_exponent :
    (chi101_chunk_055.map rowExponent).sum = 5204 := by decide +kernel
private theorem chi101_chunk_056_exponent :
    (chi101_chunk_056.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi101_chunk_057_exponent :
    (chi101_chunk_057.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi101_chunk_058_exponent :
    (chi101_chunk_058.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi101_chunk_059_exponent :
    (chi101_chunk_059.map rowExponent).sum = 5211 := by decide +kernel
private theorem chi101_chunk_060_exponent :
    (chi101_chunk_060.map rowExponent).sum = 5207 := by decide +kernel
private theorem chi101_chunk_061_exponent :
    (chi101_chunk_061.map rowExponent).sum = 5206 := by decide +kernel
private theorem chi101_chunk_062_exponent :
    (chi101_chunk_062.map rowExponent).sum = 5201 := by decide +kernel
private theorem chi101_chunk_063_exponent :
    (chi101_chunk_063.map rowExponent).sum = 5208 := by decide +kernel
private theorem chi101_chunk_064_exponent :
    (chi101_chunk_064.map rowExponent).sum = 5197 := by decide +kernel
private theorem chi101_chunk_065_exponent :
    (chi101_chunk_065.map rowExponent).sum = 5192 := by decide +kernel
private theorem chi101_chunk_066_exponent :
    (chi101_chunk_066.map rowExponent).sum = 5192 := by decide +kernel
private theorem chi101_chunk_067_exponent :
    (chi101_chunk_067.map rowExponent).sum = 5185 := by decide +kernel
private theorem chi101_chunk_068_exponent :
    (chi101_chunk_068.map rowExponent).sum = 5202 := by decide +kernel
private theorem chi101_chunk_069_exponent :
    (chi101_chunk_069.map rowExponent).sum = 5209 := by decide +kernel
private theorem chi101_chunk_070_exponent :
    (chi101_chunk_070.map rowExponent).sum = 5198 := by decide +kernel
private theorem chi101_chunk_071_exponent :
    (chi101_chunk_071.map rowExponent).sum = 5207 := by decide +kernel
private theorem chi101_chunk_072_exponent :
    (chi101_chunk_072.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi101_chunk_073_exponent :
    (chi101_chunk_073.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi101_chunk_074_exponent :
    (chi101_chunk_074.map rowExponent).sum = 5200 := by decide +kernel
private theorem chi101_chunk_075_exponent :
    (chi101_chunk_075.map rowExponent).sum = 5207 := by decide +kernel
private theorem chi101_chunk_076_exponent :
    (chi101_chunk_076.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi101_chunk_077_exponent :
    (chi101_chunk_077.map rowExponent).sum = 5201 := by decide +kernel
private theorem chi101_chunk_078_exponent :
    (chi101_chunk_078.map rowExponent).sum = 5229 := by decide +kernel
private theorem chi101_chunk_079_exponent :
    (chi101_chunk_079.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi101_chunk_080_exponent :
    (chi101_chunk_080.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi101_chunk_081_exponent :
    (chi101_chunk_081.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi101_chunk_082_exponent :
    (chi101_chunk_082.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi101_chunk_083_exponent :
    (chi101_chunk_083.map rowExponent).sum = 5230 := by decide +kernel
private theorem chi101_chunk_084_exponent :
    (chi101_chunk_084.map rowExponent).sum = 5207 := by decide +kernel
private theorem chi101_chunk_085_exponent :
    (chi101_chunk_085.map rowExponent).sum = 5235 := by decide +kernel
private theorem chi101_chunk_086_exponent :
    (chi101_chunk_086.map rowExponent).sum = 5216 := by decide +kernel
private theorem chi101_chunk_087_exponent :
    (chi101_chunk_087.map rowExponent).sum = 5233 := by decide +kernel
private theorem chi101_chunk_088_exponent :
    (chi101_chunk_088.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi101_chunk_089_exponent :
    (chi101_chunk_089.map rowExponent).sum = 5244 := by decide +kernel
private theorem chi101_chunk_090_exponent :
    (chi101_chunk_090.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi101_chunk_091_exponent :
    (chi101_chunk_091.map rowExponent).sum = 5235 := by decide +kernel
private theorem chi101_chunk_092_exponent :
    (chi101_chunk_092.map rowExponent).sum = 5238 := by decide +kernel
private theorem chi101_chunk_093_exponent :
    (chi101_chunk_093.map rowExponent).sum = 5220 := by decide +kernel
private theorem chi101_chunk_094_exponent :
    (chi101_chunk_094.map rowExponent).sum = 5238 := by decide +kernel
private theorem chi101_chunk_095_exponent :
    (chi101_chunk_095.map rowExponent).sum = 5231 := by decide +kernel
private theorem chi101_chunk_096_exponent :
    (chi101_chunk_096.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi101_chunk_097_exponent :
    (chi101_chunk_097.map rowExponent).sum = 5236 := by decide +kernel
private theorem chi101_chunk_098_exponent :
    (chi101_chunk_098.map rowExponent).sum = 5228 := by decide +kernel
private theorem chi101_chunk_099_exponent :
    (chi101_chunk_099.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi101_chunk_100_exponent :
    (chi101_chunk_100.map rowExponent).sum = 5211 := by decide +kernel
private theorem chi101_chunk_101_exponent :
    (chi101_chunk_101.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi101_chunk_102_exponent :
    (chi101_chunk_102.map rowExponent).sum = 5210 := by decide +kernel
private theorem chi101_chunk_103_exponent :
    (chi101_chunk_103.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi101_chunk_104_exponent :
    (chi101_chunk_104.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi101_chunk_105_exponent :
    (chi101_chunk_105.map rowExponent).sum = 5232 := by decide +kernel
private theorem chi101_chunk_106_exponent :
    (chi101_chunk_106.map rowExponent).sum = 5220 := by decide +kernel
private theorem chi101_chunk_107_exponent :
    (chi101_chunk_107.map rowExponent).sum = 5228 := by decide +kernel
private theorem chi101_chunk_108_exponent :
    (chi101_chunk_108.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi101_chunk_109_exponent :
    (chi101_chunk_109.map rowExponent).sum = 5229 := by decide +kernel
private theorem chi101_chunk_110_exponent :
    (chi101_chunk_110.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi101_chunk_111_exponent :
    (chi101_chunk_111.map rowExponent).sum = 5202 := by decide +kernel
private theorem chi101_chunk_112_exponent :
    (chi101_chunk_112.map rowExponent).sum = 5220 := by decide +kernel
private theorem chi101_chunk_113_exponent :
    (chi101_chunk_113.map rowExponent).sum = 5242 := by decide +kernel
private theorem chi101_chunk_114_exponent :
    (chi101_chunk_114.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi101_chunk_115_exponent :
    (chi101_chunk_115.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi101_chunk_116_exponent :
    (chi101_chunk_116.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi101_chunk_117_exponent :
    (chi101_chunk_117.map rowExponent).sum = 5215 := by decide +kernel
private theorem chi101_chunk_118_exponent :
    (chi101_chunk_118.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi101_chunk_119_exponent :
    (chi101_chunk_119.map rowExponent).sum = 5212 := by decide +kernel
private theorem chi101_chunk_120_exponent :
    (chi101_chunk_120.map rowExponent).sum = 5216 := by decide +kernel
private theorem chi101_chunk_121_exponent :
    (chi101_chunk_121.map rowExponent).sum = 5211 := by decide +kernel
private theorem chi101_chunk_122_exponent :
    (chi101_chunk_122.map rowExponent).sum = 5224 := by decide +kernel
private theorem chi101_chunk_123_exponent :
    (chi101_chunk_123.map rowExponent).sum = 5209 := by decide +kernel
private theorem chi101_chunk_124_exponent :
    (chi101_chunk_124.map rowExponent).sum = 5226 := by decide +kernel
private theorem chi101_chunk_125_exponent :
    (chi101_chunk_125.map rowExponent).sum = 5233 := by decide +kernel
private theorem chi101_chunk_126_exponent :
    (chi101_chunk_126.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi101_chunk_127_exponent :
    (chi101_chunk_127.map rowExponent).sum = 5228 := by decide +kernel
private theorem chi101_chunk_128_exponent :
    (chi101_chunk_128.map rowExponent).sum = 5222 := by decide +kernel
private theorem chi101_chunk_129_exponent :
    (chi101_chunk_129.map rowExponent).sum = 5216 := by decide +kernel
private theorem chi101_chunk_130_exponent :
    (chi101_chunk_130.map rowExponent).sum = 5231 := by decide +kernel
private theorem chi101_chunk_131_exponent :
    (chi101_chunk_131.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi101_chunk_132_exponent :
    (chi101_chunk_132.map rowExponent).sum = 5213 := by decide +kernel
private theorem chi101_chunk_133_exponent :
    (chi101_chunk_133.map rowExponent).sum = 5230 := by decide +kernel
private theorem chi101_chunk_134_exponent :
    (chi101_chunk_134.map rowExponent).sum = 5233 := by decide +kernel
private theorem chi101_chunk_135_exponent :
    (chi101_chunk_135.map rowExponent).sum = 5236 := by decide +kernel
private theorem chi101_chunk_136_exponent :
    (chi101_chunk_136.map rowExponent).sum = 5222 := by decide +kernel
private theorem chi101_chunk_137_exponent :
    (chi101_chunk_137.map rowExponent).sum = 5241 := by decide +kernel
private theorem chi101_chunk_138_exponent :
    (chi101_chunk_138.map rowExponent).sum = 5241 := by decide +kernel
private theorem chi101_chunk_139_exponent :
    (chi101_chunk_139.map rowExponent).sum = 5249 := by decide +kernel
private theorem chi101_chunk_140_exponent :
    (chi101_chunk_140.map rowExponent).sum = 5229 := by decide +kernel
private theorem chi101_chunk_141_exponent :
    (chi101_chunk_141.map rowExponent).sum = 5218 := by decide +kernel
private theorem chi101_chunk_142_exponent :
    (chi101_chunk_142.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi101_chunk_143_exponent :
    (chi101_chunk_143.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi101_chunk_144_exponent :
    (chi101_chunk_144.map rowExponent).sum = 5227 := by decide +kernel
private theorem chi101_chunk_145_exponent :
    (chi101_chunk_145.map rowExponent).sum = 5234 := by decide +kernel
private theorem chi101_chunk_146_exponent :
    (chi101_chunk_146.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi101_chunk_147_exponent :
    (chi101_chunk_147.map rowExponent).sum = 5223 := by decide +kernel
private theorem chi101_chunk_148_exponent :
    (chi101_chunk_148.map rowExponent).sum = 5222 := by decide +kernel
private theorem chi101_chunk_149_exponent :
    (chi101_chunk_149.map rowExponent).sum = 5217 := by decide +kernel
private theorem chi101_chunk_150_exponent :
    (chi101_chunk_150.map rowExponent).sum = 5218 := by decide +kernel
private theorem chi101_chunk_151_exponent :
    (chi101_chunk_151.map rowExponent).sum = 5212 := by decide +kernel
private theorem chi101_chunk_152_exponent :
    (chi101_chunk_152.map rowExponent).sum = 5225 := by decide +kernel
private theorem chi101_chunk_153_exponent :
    (chi101_chunk_153.map rowExponent).sum = 5219 := by decide +kernel
private theorem chi101_chunk_154_exponent :
    (chi101_chunk_154.map rowExponent).sum = 5221 := by decide +kernel
private theorem chi101_chunk_155_exponent :
    (chi101_chunk_155.map rowExponent).sum = 5208 := by decide +kernel
private theorem chi101_chunk_156_exponent :
    (chi101_chunk_156.map rowExponent).sum = 5201 := by decide +kernel
private theorem chi101_chunk_157_exponent :
    (chi101_chunk_157.map rowExponent).sum = 203 := by decide +kernel
private theorem chi101_chunks_exponent :
    chunksExponent chi101_chunks = 2 * 409672 := by
  rw [chi101_chunks]
  simp only [chunksExponent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    chi101_chunk_000_exponent,
    chi101_chunk_001_exponent,
    chi101_chunk_002_exponent,
    chi101_chunk_003_exponent,
    chi101_chunk_004_exponent,
    chi101_chunk_005_exponent,
    chi101_chunk_006_exponent,
    chi101_chunk_007_exponent,
    chi101_chunk_008_exponent,
    chi101_chunk_009_exponent,
    chi101_chunk_010_exponent,
    chi101_chunk_011_exponent,
    chi101_chunk_012_exponent,
    chi101_chunk_013_exponent,
    chi101_chunk_014_exponent,
    chi101_chunk_015_exponent,
    chi101_chunk_016_exponent,
    chi101_chunk_017_exponent,
    chi101_chunk_018_exponent,
    chi101_chunk_019_exponent,
    chi101_chunk_020_exponent,
    chi101_chunk_021_exponent,
    chi101_chunk_022_exponent,
    chi101_chunk_023_exponent,
    chi101_chunk_024_exponent,
    chi101_chunk_025_exponent,
    chi101_chunk_026_exponent,
    chi101_chunk_027_exponent,
    chi101_chunk_028_exponent,
    chi101_chunk_029_exponent,
    chi101_chunk_030_exponent,
    chi101_chunk_031_exponent,
    chi101_chunk_032_exponent,
    chi101_chunk_033_exponent,
    chi101_chunk_034_exponent,
    chi101_chunk_035_exponent,
    chi101_chunk_036_exponent,
    chi101_chunk_037_exponent,
    chi101_chunk_038_exponent,
    chi101_chunk_039_exponent,
    chi101_chunk_040_exponent,
    chi101_chunk_041_exponent,
    chi101_chunk_042_exponent,
    chi101_chunk_043_exponent,
    chi101_chunk_044_exponent,
    chi101_chunk_045_exponent,
    chi101_chunk_046_exponent,
    chi101_chunk_047_exponent,
    chi101_chunk_048_exponent,
    chi101_chunk_049_exponent,
    chi101_chunk_050_exponent,
    chi101_chunk_051_exponent,
    chi101_chunk_052_exponent,
    chi101_chunk_053_exponent,
    chi101_chunk_054_exponent,
    chi101_chunk_055_exponent,
    chi101_chunk_056_exponent,
    chi101_chunk_057_exponent,
    chi101_chunk_058_exponent,
    chi101_chunk_059_exponent,
    chi101_chunk_060_exponent,
    chi101_chunk_061_exponent,
    chi101_chunk_062_exponent,
    chi101_chunk_063_exponent,
    chi101_chunk_064_exponent,
    chi101_chunk_065_exponent,
    chi101_chunk_066_exponent,
    chi101_chunk_067_exponent,
    chi101_chunk_068_exponent,
    chi101_chunk_069_exponent,
    chi101_chunk_070_exponent,
    chi101_chunk_071_exponent,
    chi101_chunk_072_exponent,
    chi101_chunk_073_exponent,
    chi101_chunk_074_exponent,
    chi101_chunk_075_exponent,
    chi101_chunk_076_exponent,
    chi101_chunk_077_exponent,
    chi101_chunk_078_exponent,
    chi101_chunk_079_exponent,
    chi101_chunk_080_exponent,
    chi101_chunk_081_exponent,
    chi101_chunk_082_exponent,
    chi101_chunk_083_exponent,
    chi101_chunk_084_exponent,
    chi101_chunk_085_exponent,
    chi101_chunk_086_exponent,
    chi101_chunk_087_exponent,
    chi101_chunk_088_exponent,
    chi101_chunk_089_exponent,
    chi101_chunk_090_exponent,
    chi101_chunk_091_exponent,
    chi101_chunk_092_exponent,
    chi101_chunk_093_exponent,
    chi101_chunk_094_exponent,
    chi101_chunk_095_exponent,
    chi101_chunk_096_exponent,
    chi101_chunk_097_exponent,
    chi101_chunk_098_exponent,
    chi101_chunk_099_exponent,
    chi101_chunk_100_exponent,
    chi101_chunk_101_exponent,
    chi101_chunk_102_exponent,
    chi101_chunk_103_exponent,
    chi101_chunk_104_exponent,
    chi101_chunk_105_exponent,
    chi101_chunk_106_exponent,
    chi101_chunk_107_exponent,
    chi101_chunk_108_exponent,
    chi101_chunk_109_exponent,
    chi101_chunk_110_exponent,
    chi101_chunk_111_exponent,
    chi101_chunk_112_exponent,
    chi101_chunk_113_exponent,
    chi101_chunk_114_exponent,
    chi101_chunk_115_exponent,
    chi101_chunk_116_exponent,
    chi101_chunk_117_exponent,
    chi101_chunk_118_exponent,
    chi101_chunk_119_exponent,
    chi101_chunk_120_exponent,
    chi101_chunk_121_exponent,
    chi101_chunk_122_exponent,
    chi101_chunk_123_exponent,
    chi101_chunk_124_exponent,
    chi101_chunk_125_exponent,
    chi101_chunk_126_exponent,
    chi101_chunk_127_exponent,
    chi101_chunk_128_exponent,
    chi101_chunk_129_exponent,
    chi101_chunk_130_exponent,
    chi101_chunk_131_exponent,
    chi101_chunk_132_exponent,
    chi101_chunk_133_exponent,
    chi101_chunk_134_exponent,
    chi101_chunk_135_exponent,
    chi101_chunk_136_exponent,
    chi101_chunk_137_exponent,
    chi101_chunk_138_exponent,
    chi101_chunk_139_exponent,
    chi101_chunk_140_exponent,
    chi101_chunk_141_exponent,
    chi101_chunk_142_exponent,
    chi101_chunk_143_exponent,
    chi101_chunk_144_exponent,
    chi101_chunk_145_exponent,
    chi101_chunk_146_exponent,
    chi101_chunk_147_exponent,
    chi101_chunk_148_exponent,
    chi101_chunk_149_exponent,
    chi101_chunk_150_exponent,
    chi101_chunk_151_exponent,
    chi101_chunk_152_exponent,
    chi101_chunk_153_exponent,
    chi101_chunk_154_exponent,
    chi101_chunk_155_exponent,
    chi101_chunk_156_exponent,
    chi101_chunk_157_exponent]
  decide

/-- Each tail step checks one 256-row chunk from an explicit small state. -/
private theorem chi101_tail_158 :
    foldFrom (7, 2) [] = (7, 2) := rfl
private theorem chi101_tail_157 :
    foldFrom (7, 5) [chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_157.foldl pairStep (7, 5) = (7, 2) by decide +kernel]
  exact chi101_tail_158
private theorem chi101_tail_156 :
    foldFrom (1, 4) [chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_156.foldl pairStep (1, 4) = (7, 5) by decide +kernel]
  exact chi101_tail_157
private theorem chi101_tail_155 :
    foldFrom (5, 4) [chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_155.foldl pairStep (5, 4) = (1, 4) by decide +kernel]
  exact chi101_tail_156
private theorem chi101_tail_154 :
    foldFrom (7, 2) [chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_154.foldl pairStep (7, 2) = (5, 4) by decide +kernel]
  exact chi101_tail_155
private theorem chi101_tail_153 :
    foldFrom (7, 1) [chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_153.foldl pairStep (7, 1) = (7, 2) by decide +kernel]
  exact chi101_tail_154
private theorem chi101_tail_152 :
    foldFrom (5, 1) [chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_152.foldl pairStep (5, 1) = (7, 1) by decide +kernel]
  exact chi101_tail_153
private theorem chi101_tail_151 :
    foldFrom (7, 1) [chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_151.foldl pairStep (7, 1) = (5, 1) by decide +kernel]
  exact chi101_tail_152
private theorem chi101_tail_150 :
    foldFrom (7, 5) [chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_150.foldl pairStep (7, 5) = (7, 1) by decide +kernel]
  exact chi101_tail_151
private theorem chi101_tail_149 :
    foldFrom (5, 4) [chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_149.foldl pairStep (5, 4) = (7, 5) by decide +kernel]
  exact chi101_tail_150
private theorem chi101_tail_148 :
    foldFrom (5, 1) [chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_148.foldl pairStep (5, 1) = (5, 4) by decide +kernel]
  exact chi101_tail_149
private theorem chi101_tail_147 :
    foldFrom (5, 4) [chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_147.foldl pairStep (5, 4) = (5, 1) by decide +kernel]
  exact chi101_tail_148
private theorem chi101_tail_146 :
    foldFrom (5, 0) [chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_146.foldl pairStep (5, 0) = (5, 4) by decide +kernel]
  exact chi101_tail_147
private theorem chi101_tail_145 :
    foldFrom (3, 6) [chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_145.foldl pairStep (3, 6) = (5, 0) by decide +kernel]
  exact chi101_tail_146
private theorem chi101_tail_144 :
    foldFrom (5, 6) [chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_144.foldl pairStep (5, 6) = (3, 6) by decide +kernel]
  exact chi101_tail_145
private theorem chi101_tail_143 :
    foldFrom (5, 3) [chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_143.foldl pairStep (5, 3) = (5, 6) by decide +kernel]
  exact chi101_tail_144
private theorem chi101_tail_142 :
    foldFrom (5, 2) [chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_142.foldl pairStep (5, 2) = (5, 3) by decide +kernel]
  exact chi101_tail_143
private theorem chi101_tail_141 :
    foldFrom (1, 2) [chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_141.foldl pairStep (1, 2) = (5, 2) by decide +kernel]
  exact chi101_tail_142
private theorem chi101_tail_140 :
    foldFrom (7, 3) [chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_140.foldl pairStep (7, 3) = (1, 2) by decide +kernel]
  exact chi101_tail_141
private theorem chi101_tail_139 :
    foldFrom (3, 0) [chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_139.foldl pairStep (3, 0) = (7, 3) by decide +kernel]
  exact chi101_tail_140
private theorem chi101_tail_138 :
    foldFrom (3, 6) [chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_138.foldl pairStep (3, 6) = (3, 0) by decide +kernel]
  exact chi101_tail_139
private theorem chi101_tail_137 :
    foldFrom (5, 6) [chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_137.foldl pairStep (5, 6) = (3, 6) by decide +kernel]
  exact chi101_tail_138
private theorem chi101_tail_136 :
    foldFrom (3, 3) [chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_136.foldl pairStep (3, 3) = (5, 6) by decide +kernel]
  exact chi101_tail_137
private theorem chi101_tail_135 :
    foldFrom (1, 6) [chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_135.foldl pairStep (1, 6) = (3, 3) by decide +kernel]
  exact chi101_tail_136
private theorem chi101_tail_134 :
    foldFrom (3, 1) [chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_134.foldl pairStep (3, 1) = (1, 6) by decide +kernel]
  exact chi101_tail_135
private theorem chi101_tail_133 :
    foldFrom (1, 0) [chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_133.foldl pairStep (1, 0) = (3, 1) by decide +kernel]
  exact chi101_tail_134
private theorem chi101_tail_132 :
    foldFrom (3, 4) [chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_132.foldl pairStep (3, 4) = (1, 0) by decide +kernel]
  exact chi101_tail_133
private theorem chi101_tail_131 :
    foldFrom (3, 5) [chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_131.foldl pairStep (3, 5) = (3, 4) by decide +kernel]
  exact chi101_tail_132
private theorem chi101_tail_130 :
    foldFrom (5, 4) [chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_130.foldl pairStep (5, 4) = (3, 5) by decide +kernel]
  exact chi101_tail_131
private theorem chi101_tail_129 :
    foldFrom (7, 3) [chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_129.foldl pairStep (7, 3) = (5, 4) by decide +kernel]
  exact chi101_tail_130
private theorem chi101_tail_128 :
    foldFrom (5, 4) [chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_128.foldl pairStep (5, 4) = (7, 3) by decide +kernel]
  exact chi101_tail_129
private theorem chi101_tail_127 :
    foldFrom (5, 6) [chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_127.foldl pairStep (5, 6) = (5, 4) by decide +kernel]
  exact chi101_tail_128
private theorem chi101_tail_126 :
    foldFrom (3, 1) [chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_126.foldl pairStep (3, 1) = (5, 6) by decide +kernel]
  exact chi101_tail_127
private theorem chi101_tail_125 :
    foldFrom (5, 3) [chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_125.foldl pairStep (5, 3) = (3, 1) by decide +kernel]
  exact chi101_tail_126
private theorem chi101_tail_124 :
    foldFrom (3, 2) [chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_124.foldl pairStep (3, 2) = (5, 3) by decide +kernel]
  exact chi101_tail_125
private theorem chi101_tail_123 :
    foldFrom (3, 0) [chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_123.foldl pairStep (3, 0) = (3, 2) by decide +kernel]
  exact chi101_tail_124
private theorem chi101_tail_122 :
    foldFrom (7, 4) [chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_122.foldl pairStep (7, 4) = (3, 0) by decide +kernel]
  exact chi101_tail_123
private theorem chi101_tail_121 :
    foldFrom (5, 3) [chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_121.foldl pairStep (5, 3) = (7, 4) by decide +kernel]
  exact chi101_tail_122
private theorem chi101_tail_120 :
    foldFrom (7, 5) [chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_120.foldl pairStep (7, 5) = (5, 3) by decide +kernel]
  exact chi101_tail_121
private theorem chi101_tail_119 :
    foldFrom (1, 2) [chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_119.foldl pairStep (1, 2) = (7, 5) by decide +kernel]
  exact chi101_tail_120
private theorem chi101_tail_118 :
    foldFrom (3, 1) [chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_118.foldl pairStep (3, 1) = (1, 2) by decide +kernel]
  exact chi101_tail_119
private theorem chi101_tail_117 :
    foldFrom (7, 6) [chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_117.foldl pairStep (7, 6) = (3, 1) by decide +kernel]
  exact chi101_tail_118
private theorem chi101_tail_116 :
    foldFrom (1, 7) [chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_116.foldl pairStep (1, 7) = (7, 6) by decide +kernel]
  exact chi101_tail_117
private theorem chi101_tail_115 :
    foldFrom (3, 5) [chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_115.foldl pairStep (3, 5) = (1, 7) by decide +kernel]
  exact chi101_tail_116
private theorem chi101_tail_114 :
    foldFrom (3, 2) [chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_114.foldl pairStep (3, 2) = (3, 5) by decide +kernel]
  exact chi101_tail_115
private theorem chi101_tail_113 :
    foldFrom (5, 7) [chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_113.foldl pairStep (5, 7) = (3, 2) by decide +kernel]
  exact chi101_tail_114
private theorem chi101_tail_112 :
    foldFrom (7, 4) [chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_112.foldl pairStep (7, 4) = (5, 7) by decide +kernel]
  exact chi101_tail_113
private theorem chi101_tail_111 :
    foldFrom (7, 1) [chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_111.foldl pairStep (7, 1) = (7, 4) by decide +kernel]
  exact chi101_tail_112
private theorem chi101_tail_110 :
    foldFrom (7, 7) [chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_110.foldl pairStep (7, 7) = (7, 1) by decide +kernel]
  exact chi101_tail_111
private theorem chi101_tail_109 :
    foldFrom (7, 2) [chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_109.foldl pairStep (7, 2) = (7, 7) by decide +kernel]
  exact chi101_tail_110
private theorem chi101_tail_108 :
    foldFrom (1, 0) [chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_108.foldl pairStep (1, 0) = (7, 2) by decide +kernel]
  exact chi101_tail_109
private theorem chi101_tail_107 :
    foldFrom (5, 5) [chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_107.foldl pairStep (5, 5) = (1, 0) by decide +kernel]
  exact chi101_tail_108
private theorem chi101_tail_106 :
    foldFrom (7, 0) [chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_106.foldl pairStep (7, 0) = (5, 5) by decide +kernel]
  exact chi101_tail_107
private theorem chi101_tail_105 :
    foldFrom (5, 6) [chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_105.foldl pairStep (5, 6) = (7, 0) by decide +kernel]
  exact chi101_tail_106
private theorem chi101_tail_104 :
    foldFrom (3, 2) [chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_104.foldl pairStep (3, 2) = (5, 6) by decide +kernel]
  exact chi101_tail_105
private theorem chi101_tail_103 :
    foldFrom (5, 5) [chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_103.foldl pairStep (5, 5) = (3, 2) by decide +kernel]
  exact chi101_tail_104
private theorem chi101_tail_102 :
    foldFrom (3, 3) [chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_102.foldl pairStep (3, 3) = (5, 5) by decide +kernel]
  exact chi101_tail_103
private theorem chi101_tail_101 :
    foldFrom (7, 6) [chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_101.foldl pairStep (7, 6) = (3, 3) by decide +kernel]
  exact chi101_tail_102
private theorem chi101_tail_100 :
    foldFrom (5, 3) [chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_100.foldl pairStep (5, 3) = (7, 6) by decide +kernel]
  exact chi101_tail_101
private theorem chi101_tail_099 :
    foldFrom (5, 1) [chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_099.foldl pairStep (5, 1) = (5, 3) by decide +kernel]
  exact chi101_tail_100
private theorem chi101_tail_098 :
    foldFrom (5, 5) [chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_098.foldl pairStep (5, 5) = (5, 1) by decide +kernel]
  exact chi101_tail_099
private theorem chi101_tail_097 :
    foldFrom (5, 2) [chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_097.foldl pairStep (5, 2) = (5, 5) by decide +kernel]
  exact chi101_tail_098
private theorem chi101_tail_096 :
    foldFrom (1, 7) [chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_096.foldl pairStep (1, 7) = (5, 2) by decide +kernel]
  exact chi101_tail_097
private theorem chi101_tail_095 :
    foldFrom (1, 1) [chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_095.foldl pairStep (1, 1) = (1, 7) by decide +kernel]
  exact chi101_tail_096
private theorem chi101_tail_094 :
    foldFrom (3, 2) [chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_094.foldl pairStep (3, 2) = (1, 1) by decide +kernel]
  exact chi101_tail_095
private theorem chi101_tail_093 :
    foldFrom (5, 2) [chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_093.foldl pairStep (5, 2) = (3, 2) by decide +kernel]
  exact chi101_tail_094
private theorem chi101_tail_092 :
    foldFrom (1, 4) [chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_092.foldl pairStep (1, 4) = (5, 2) by decide +kernel]
  exact chi101_tail_093
private theorem chi101_tail_091 :
    foldFrom (1, 1) [chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_091.foldl pairStep (1, 1) = (1, 4) by decide +kernel]
  exact chi101_tail_092
private theorem chi101_tail_090 :
    foldFrom (1, 7) [chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_090.foldl pairStep (1, 7) = (1, 1) by decide +kernel]
  exact chi101_tail_091
private theorem chi101_tail_089 :
    foldFrom (3, 0) [chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_089.foldl pairStep (3, 0) = (1, 7) by decide +kernel]
  exact chi101_tail_090
private theorem chi101_tail_088 :
    foldFrom (1, 4) [chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_088.foldl pairStep (1, 4) = (3, 0) by decide +kernel]
  exact chi101_tail_089
private theorem chi101_tail_087 :
    foldFrom (7, 5) [chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_087.foldl pairStep (7, 5) = (1, 4) by decide +kernel]
  exact chi101_tail_088
private theorem chi101_tail_086 :
    foldFrom (7, 6) [chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_086.foldl pairStep (7, 6) = (7, 5) by decide +kernel]
  exact chi101_tail_087
private theorem chi101_tail_085 :
    foldFrom (5, 1) [chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_085.foldl pairStep (5, 1) = (7, 6) by decide +kernel]
  exact chi101_tail_086
private theorem chi101_tail_084 :
    foldFrom (5, 1) [chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_084.foldl pairStep (5, 1) = (5, 1) by decide +kernel]
  exact chi101_tail_085
private theorem chi101_tail_083 :
    foldFrom (1, 4) [chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_083.foldl pairStep (1, 4) = (5, 1) by decide +kernel]
  exact chi101_tail_084
private theorem chi101_tail_082 :
    foldFrom (5, 2) [chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_082.foldl pairStep (5, 2) = (1, 4) by decide +kernel]
  exact chi101_tail_083
private theorem chi101_tail_081 :
    foldFrom (3, 0) [chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_081.foldl pairStep (3, 0) = (5, 2) by decide +kernel]
  exact chi101_tail_082
private theorem chi101_tail_080 :
    foldFrom (1, 0) [chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_080.foldl pairStep (1, 0) = (3, 0) by decide +kernel]
  exact chi101_tail_081
private theorem chi101_tail_079 :
    foldFrom (3, 0) [chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_079.foldl pairStep (3, 0) = (1, 0) by decide +kernel]
  exact chi101_tail_080
private theorem chi101_tail_078 :
    foldFrom (7, 0) [chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_078.foldl pairStep (7, 0) = (3, 0) by decide +kernel]
  exact chi101_tail_079
private theorem chi101_tail_077 :
    foldFrom (5, 5) [chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_077.foldl pairStep (5, 5) = (7, 0) by decide +kernel]
  exact chi101_tail_078
private theorem chi101_tail_076 :
    foldFrom (7, 6) [chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_076.foldl pairStep (7, 6) = (5, 5) by decide +kernel]
  exact chi101_tail_077
private theorem chi101_tail_075 :
    foldFrom (1, 7) [chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_075.foldl pairStep (1, 7) = (7, 6) by decide +kernel]
  exact chi101_tail_076
private theorem chi101_tail_074 :
    foldFrom (5, 7) [chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_074.foldl pairStep (5, 7) = (1, 7) by decide +kernel]
  exact chi101_tail_075
private theorem chi101_tail_073 :
    foldFrom (1, 4) [chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_073.foldl pairStep (1, 4) = (5, 7) by decide +kernel]
  exact chi101_tail_074
private theorem chi101_tail_072 :
    foldFrom (1, 2) [chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_072.foldl pairStep (1, 2) = (1, 4) by decide +kernel]
  exact chi101_tail_073
private theorem chi101_tail_071 :
    foldFrom (1, 5) [chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_071.foldl pairStep (1, 5) = (1, 2) by decide +kernel]
  exact chi101_tail_072
private theorem chi101_tail_070 :
    foldFrom (1, 1) [chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_070.foldl pairStep (1, 1) = (1, 5) by decide +kernel]
  exact chi101_tail_071
private theorem chi101_tail_069 :
    foldFrom (5, 0) [chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_069.foldl pairStep (5, 0) = (1, 1) by decide +kernel]
  exact chi101_tail_070
private theorem chi101_tail_068 :
    foldFrom (5, 1) [chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_068.foldl pairStep (5, 1) = (5, 0) by decide +kernel]
  exact chi101_tail_069
private theorem chi101_tail_067 :
    foldFrom (5, 2) [chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_067.foldl pairStep (5, 2) = (5, 1) by decide +kernel]
  exact chi101_tail_068
private theorem chi101_tail_066 :
    foldFrom (7, 5) [chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_066.foldl pairStep (7, 5) = (5, 2) by decide +kernel]
  exact chi101_tail_067
private theorem chi101_tail_065 :
    foldFrom (1, 3) [chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_065.foldl pairStep (1, 3) = (7, 5) by decide +kernel]
  exact chi101_tail_066
private theorem chi101_tail_064 :
    foldFrom (1, 7) [chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_064.foldl pairStep (1, 7) = (1, 3) by decide +kernel]
  exact chi101_tail_065
private theorem chi101_tail_063 :
    foldFrom (1, 5) [chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_063.foldl pairStep (1, 5) = (1, 7) by decide +kernel]
  exact chi101_tail_064
private theorem chi101_tail_062 :
    foldFrom (5, 2) [chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_062.foldl pairStep (5, 2) = (1, 5) by decide +kernel]
  exact chi101_tail_063
private theorem chi101_tail_061 :
    foldFrom (7, 4) [chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_061.foldl pairStep (7, 4) = (5, 2) by decide +kernel]
  exact chi101_tail_062
private theorem chi101_tail_060 :
    foldFrom (1, 7) [chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_060.foldl pairStep (1, 7) = (7, 4) by decide +kernel]
  exact chi101_tail_061
private theorem chi101_tail_059 :
    foldFrom (7, 5) [chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_059.foldl pairStep (7, 5) = (1, 7) by decide +kernel]
  exact chi101_tail_060
private theorem chi101_tail_058 :
    foldFrom (5, 3) [chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_058.foldl pairStep (5, 3) = (7, 5) by decide +kernel]
  exact chi101_tail_059
private theorem chi101_tail_057 :
    foldFrom (7, 4) [chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_057.foldl pairStep (7, 4) = (5, 3) by decide +kernel]
  exact chi101_tail_058
private theorem chi101_tail_056 :
    foldFrom (7, 0) [chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_056.foldl pairStep (7, 0) = (7, 4) by decide +kernel]
  exact chi101_tail_057
private theorem chi101_tail_055 :
    foldFrom (5, 2) [chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_055.foldl pairStep (5, 2) = (7, 0) by decide +kernel]
  exact chi101_tail_056
private theorem chi101_tail_054 :
    foldFrom (5, 2) [chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_054.foldl pairStep (5, 2) = (5, 2) by decide +kernel]
  exact chi101_tail_055
private theorem chi101_tail_053 :
    foldFrom (5, 4) [chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_053.foldl pairStep (5, 4) = (5, 2) by decide +kernel]
  exact chi101_tail_054
private theorem chi101_tail_052 :
    foldFrom (7, 1) [chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_052.foldl pairStep (7, 1) = (5, 4) by decide +kernel]
  exact chi101_tail_053
private theorem chi101_tail_051 :
    foldFrom (3, 1) [chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_051.foldl pairStep (3, 1) = (7, 1) by decide +kernel]
  exact chi101_tail_052
private theorem chi101_tail_050 :
    foldFrom (3, 7) [chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_050.foldl pairStep (3, 7) = (3, 1) by decide +kernel]
  exact chi101_tail_051
private theorem chi101_tail_049 :
    foldFrom (7, 1) [chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_049.foldl pairStep (7, 1) = (3, 7) by decide +kernel]
  exact chi101_tail_050
private theorem chi101_tail_048 :
    foldFrom (5, 7) [chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_048.foldl pairStep (5, 7) = (7, 1) by decide +kernel]
  exact chi101_tail_049
private theorem chi101_tail_047 :
    foldFrom (3, 4) [chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_047.foldl pairStep (3, 4) = (5, 7) by decide +kernel]
  exact chi101_tail_048
private theorem chi101_tail_046 :
    foldFrom (3, 7) [chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_046.foldl pairStep (3, 7) = (3, 4) by decide +kernel]
  exact chi101_tail_047
private theorem chi101_tail_045 :
    foldFrom (7, 4) [chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_045.foldl pairStep (7, 4) = (3, 7) by decide +kernel]
  exact chi101_tail_046
private theorem chi101_tail_044 :
    foldFrom (3, 3) [chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_044.foldl pairStep (3, 3) = (7, 4) by decide +kernel]
  exact chi101_tail_045
private theorem chi101_tail_043 :
    foldFrom (5, 2) [chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_043.foldl pairStep (5, 2) = (3, 3) by decide +kernel]
  exact chi101_tail_044
private theorem chi101_tail_042 :
    foldFrom (3, 6) [chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_042.foldl pairStep (3, 6) = (5, 2) by decide +kernel]
  exact chi101_tail_043
private theorem chi101_tail_041 :
    foldFrom (3, 4) [chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_041.foldl pairStep (3, 4) = (3, 6) by decide +kernel]
  exact chi101_tail_042
private theorem chi101_tail_040 :
    foldFrom (7, 3) [chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_040.foldl pairStep (7, 3) = (3, 4) by decide +kernel]
  exact chi101_tail_041
private theorem chi101_tail_039 :
    foldFrom (5, 3) [chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_039.foldl pairStep (5, 3) = (7, 3) by decide +kernel]
  exact chi101_tail_040
private theorem chi101_tail_038 :
    foldFrom (7, 7) [chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_038.foldl pairStep (7, 7) = (5, 3) by decide +kernel]
  exact chi101_tail_039
private theorem chi101_tail_037 :
    foldFrom (5, 5) [chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_037.foldl pairStep (5, 5) = (7, 7) by decide +kernel]
  exact chi101_tail_038
private theorem chi101_tail_036 :
    foldFrom (3, 7) [chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_036.foldl pairStep (3, 7) = (5, 5) by decide +kernel]
  exact chi101_tail_037
private theorem chi101_tail_035 :
    foldFrom (5, 1) [chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_035.foldl pairStep (5, 1) = (3, 7) by decide +kernel]
  exact chi101_tail_036
private theorem chi101_tail_034 :
    foldFrom (7, 3) [chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_034.foldl pairStep (7, 3) = (5, 1) by decide +kernel]
  exact chi101_tail_035
private theorem chi101_tail_033 :
    foldFrom (7, 7) [chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_033.foldl pairStep (7, 7) = (7, 3) by decide +kernel]
  exact chi101_tail_034
private theorem chi101_tail_032 :
    foldFrom (1, 4) [chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_032.foldl pairStep (1, 4) = (7, 7) by decide +kernel]
  exact chi101_tail_033
private theorem chi101_tail_031 :
    foldFrom (1, 7) [chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_031.foldl pairStep (1, 7) = (1, 4) by decide +kernel]
  exact chi101_tail_032
private theorem chi101_tail_030 :
    foldFrom (1, 1) [chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_030.foldl pairStep (1, 1) = (1, 7) by decide +kernel]
  exact chi101_tail_031
private theorem chi101_tail_029 :
    foldFrom (7, 3) [chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_029.foldl pairStep (7, 3) = (1, 1) by decide +kernel]
  exact chi101_tail_030
private theorem chi101_tail_028 :
    foldFrom (5, 2) [chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_028.foldl pairStep (5, 2) = (7, 3) by decide +kernel]
  exact chi101_tail_029
private theorem chi101_tail_027 :
    foldFrom (1, 7) [chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_027.foldl pairStep (1, 7) = (5, 2) by decide +kernel]
  exact chi101_tail_028
private theorem chi101_tail_026 :
    foldFrom (1, 4) [chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_026.foldl pairStep (1, 4) = (1, 7) by decide +kernel]
  exact chi101_tail_027
private theorem chi101_tail_025 :
    foldFrom (7, 7) [chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_025.foldl pairStep (7, 7) = (1, 4) by decide +kernel]
  exact chi101_tail_026
private theorem chi101_tail_024 :
    foldFrom (7, 2) [chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_024.foldl pairStep (7, 2) = (7, 7) by decide +kernel]
  exact chi101_tail_025
private theorem chi101_tail_023 :
    foldFrom (5, 2) [chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_023.foldl pairStep (5, 2) = (7, 2) by decide +kernel]
  exact chi101_tail_024
private theorem chi101_tail_022 :
    foldFrom (5, 2) [chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_022.foldl pairStep (5, 2) = (5, 2) by decide +kernel]
  exact chi101_tail_023
private theorem chi101_tail_021 :
    foldFrom (5, 7) [chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_021.foldl pairStep (5, 7) = (5, 2) by decide +kernel]
  exact chi101_tail_022
private theorem chi101_tail_020 :
    foldFrom (1, 0) [chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_020.foldl pairStep (1, 0) = (5, 7) by decide +kernel]
  exact chi101_tail_021
private theorem chi101_tail_019 :
    foldFrom (7, 7) [chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_019.foldl pairStep (7, 7) = (1, 0) by decide +kernel]
  exact chi101_tail_020
private theorem chi101_tail_018 :
    foldFrom (5, 3) [chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_018.foldl pairStep (5, 3) = (7, 7) by decide +kernel]
  exact chi101_tail_019
private theorem chi101_tail_017 :
    foldFrom (5, 6) [chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_017.foldl pairStep (5, 6) = (5, 3) by decide +kernel]
  exact chi101_tail_018
private theorem chi101_tail_016 :
    foldFrom (1, 6) [chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_016.foldl pairStep (1, 6) = (5, 6) by decide +kernel]
  exact chi101_tail_017
private theorem chi101_tail_015 :
    foldFrom (1, 7) [chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_015.foldl pairStep (1, 7) = (1, 6) by decide +kernel]
  exact chi101_tail_016
private theorem chi101_tail_014 :
    foldFrom (7, 0) [chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_014.foldl pairStep (7, 0) = (1, 7) by decide +kernel]
  exact chi101_tail_015
private theorem chi101_tail_013 :
    foldFrom (1, 7) [chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_013.foldl pairStep (1, 7) = (7, 0) by decide +kernel]
  exact chi101_tail_014
private theorem chi101_tail_012 :
    foldFrom (7, 6) [chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_012.foldl pairStep (7, 6) = (1, 7) by decide +kernel]
  exact chi101_tail_013
private theorem chi101_tail_011 :
    foldFrom (1, 5) [chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_011.foldl pairStep (1, 5) = (7, 6) by decide +kernel]
  exact chi101_tail_012
private theorem chi101_tail_010 :
    foldFrom (1, 6) [chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_010.foldl pairStep (1, 6) = (1, 5) by decide +kernel]
  exact chi101_tail_011
private theorem chi101_tail_009 :
    foldFrom (5, 2) [chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_009.foldl pairStep (5, 2) = (1, 6) by decide +kernel]
  exact chi101_tail_010
private theorem chi101_tail_008 :
    foldFrom (5, 6) [chi101_chunk_008, chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_008.foldl pairStep (5, 6) = (5, 2) by decide +kernel]
  exact chi101_tail_009
private theorem chi101_tail_007 :
    foldFrom (1, 5) [chi101_chunk_007, chi101_chunk_008, chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_007.foldl pairStep (1, 5) = (5, 6) by decide +kernel]
  exact chi101_tail_008
private theorem chi101_tail_006 :
    foldFrom (7, 3) [chi101_chunk_006, chi101_chunk_007, chi101_chunk_008, chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_006.foldl pairStep (7, 3) = (1, 5) by decide +kernel]
  exact chi101_tail_007
private theorem chi101_tail_005 :
    foldFrom (1, 1) [chi101_chunk_005, chi101_chunk_006, chi101_chunk_007, chi101_chunk_008, chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_005.foldl pairStep (1, 1) = (7, 3) by decide +kernel]
  exact chi101_tail_006
private theorem chi101_tail_004 :
    foldFrom (1, 6) [chi101_chunk_004, chi101_chunk_005, chi101_chunk_006, chi101_chunk_007, chi101_chunk_008, chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_004.foldl pairStep (1, 6) = (1, 1) by decide +kernel]
  exact chi101_tail_005
private theorem chi101_tail_003 :
    foldFrom (3, 7) [chi101_chunk_003, chi101_chunk_004, chi101_chunk_005, chi101_chunk_006, chi101_chunk_007, chi101_chunk_008, chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_003.foldl pairStep (3, 7) = (1, 6) by decide +kernel]
  exact chi101_tail_004
private theorem chi101_tail_002 :
    foldFrom (3, 5) [chi101_chunk_002, chi101_chunk_003, chi101_chunk_004, chi101_chunk_005, chi101_chunk_006, chi101_chunk_007, chi101_chunk_008, chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_002.foldl pairStep (3, 5) = (3, 7) by decide +kernel]
  exact chi101_tail_003
private theorem chi101_tail_001 :
    foldFrom (5, 6) [chi101_chunk_001, chi101_chunk_002, chi101_chunk_003, chi101_chunk_004, chi101_chunk_005, chi101_chunk_006, chi101_chunk_007, chi101_chunk_008, chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_001.foldl pairStep (5, 6) = (3, 5) by decide +kernel]
  exact chi101_tail_002
private theorem chi101_tail_000 :
    foldFrom (1, 0) [chi101_chunk_000, chi101_chunk_001, chi101_chunk_002, chi101_chunk_003, chi101_chunk_004, chi101_chunk_005, chi101_chunk_006, chi101_chunk_007, chi101_chunk_008, chi101_chunk_009, chi101_chunk_010, chi101_chunk_011, chi101_chunk_012, chi101_chunk_013, chi101_chunk_014, chi101_chunk_015, chi101_chunk_016, chi101_chunk_017, chi101_chunk_018, chi101_chunk_019, chi101_chunk_020, chi101_chunk_021, chi101_chunk_022, chi101_chunk_023, chi101_chunk_024, chi101_chunk_025, chi101_chunk_026, chi101_chunk_027, chi101_chunk_028, chi101_chunk_029, chi101_chunk_030, chi101_chunk_031, chi101_chunk_032, chi101_chunk_033, chi101_chunk_034, chi101_chunk_035, chi101_chunk_036, chi101_chunk_037, chi101_chunk_038, chi101_chunk_039, chi101_chunk_040, chi101_chunk_041, chi101_chunk_042, chi101_chunk_043, chi101_chunk_044, chi101_chunk_045, chi101_chunk_046, chi101_chunk_047, chi101_chunk_048, chi101_chunk_049, chi101_chunk_050, chi101_chunk_051, chi101_chunk_052, chi101_chunk_053, chi101_chunk_054, chi101_chunk_055, chi101_chunk_056, chi101_chunk_057, chi101_chunk_058, chi101_chunk_059, chi101_chunk_060, chi101_chunk_061, chi101_chunk_062, chi101_chunk_063, chi101_chunk_064, chi101_chunk_065, chi101_chunk_066, chi101_chunk_067, chi101_chunk_068, chi101_chunk_069, chi101_chunk_070, chi101_chunk_071, chi101_chunk_072, chi101_chunk_073, chi101_chunk_074, chi101_chunk_075, chi101_chunk_076, chi101_chunk_077, chi101_chunk_078, chi101_chunk_079, chi101_chunk_080, chi101_chunk_081, chi101_chunk_082, chi101_chunk_083, chi101_chunk_084, chi101_chunk_085, chi101_chunk_086, chi101_chunk_087, chi101_chunk_088, chi101_chunk_089, chi101_chunk_090, chi101_chunk_091, chi101_chunk_092, chi101_chunk_093, chi101_chunk_094, chi101_chunk_095, chi101_chunk_096, chi101_chunk_097, chi101_chunk_098, chi101_chunk_099, chi101_chunk_100, chi101_chunk_101, chi101_chunk_102, chi101_chunk_103, chi101_chunk_104, chi101_chunk_105, chi101_chunk_106, chi101_chunk_107, chi101_chunk_108, chi101_chunk_109, chi101_chunk_110, chi101_chunk_111, chi101_chunk_112, chi101_chunk_113, chi101_chunk_114, chi101_chunk_115, chi101_chunk_116, chi101_chunk_117, chi101_chunk_118, chi101_chunk_119, chi101_chunk_120, chi101_chunk_121, chi101_chunk_122, chi101_chunk_123, chi101_chunk_124, chi101_chunk_125, chi101_chunk_126, chi101_chunk_127, chi101_chunk_128, chi101_chunk_129, chi101_chunk_130, chi101_chunk_131, chi101_chunk_132, chi101_chunk_133, chi101_chunk_134, chi101_chunk_135, chi101_chunk_136, chi101_chunk_137, chi101_chunk_138, chi101_chunk_139, chi101_chunk_140, chi101_chunk_141, chi101_chunk_142, chi101_chunk_143, chi101_chunk_144, chi101_chunk_145, chi101_chunk_146, chi101_chunk_147, chi101_chunk_148, chi101_chunk_149, chi101_chunk_150, chi101_chunk_151, chi101_chunk_152, chi101_chunk_153, chi101_chunk_154, chi101_chunk_155, chi101_chunk_156, chi101_chunk_157] = (7, 2) := by
  unfold foldFrom
  rw [List.foldl_cons]
  rw [show chi101_chunk_000.foldl pairStep (1, 0) = (5, 6) by decide +kernel]
  exact chi101_tail_001
private theorem chi101_chunks_pair :
    chunksPair chi101_chunks = (7, 2) := by
  change foldFrom (1, 0) chi101_chunks = (7, 2)
  rw [chi101_chunks]
  exact chi101_tail_000

theorem chi101_ramifiedTwo_isSquare :
    IsSquare (algebraMap K28Cubic.K (New.LocField ramifiedTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K chi101_integral)) := by
  apply square_ramified_of_residue chi101_data 409672 1
  · rw [chi101_data]
    decide +kernel
  · rw [chi101_data, exponent_flatten]
    exact chi101_chunks_exponent
  · rw [chi101_data, pairProduct_flatten]
    exact chi101_chunks_pair

#print sig chi101_ramifiedTwo_isSquare
#print axioms chi101_ramifiedTwo_isSquare

end Elkies28.RamifiedTwoRepair
