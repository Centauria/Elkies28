import P13SolArith

/-! Staged kernel computation on the actual source chunks.
Each theorem covers at most 256 rows; no input row is copied here. -/

namespace Elkies28.ThirteenLocalSquares
open K28KummerWitnessData

set_option maxRecDepth 262144
set_option maxHeartbeats 12000000

theorem chi110_chunk_000_stats : chunkStats chi110_chunk_000 =
    ⟨256, 7, (2, 11)⟩ := by decide +kernel

theorem chi110_chunk_001_stats : chunkStats chi110_chunk_001 =
    ⟨256, 12, (4, 8)⟩ := by decide +kernel

theorem chi110_chunk_002_stats : chunkStats chi110_chunk_002 =
    ⟨256, 6, (4, 0)⟩ := by decide +kernel

theorem chi110_chunk_003_stats : chunkStats chi110_chunk_003 =
    ⟨256, 8, (4, 5)⟩ := by decide +kernel

theorem chi110_chunk_004_stats : chunkStats chi110_chunk_004 =
    ⟨256, 5, (0, 2)⟩ := by decide +kernel

theorem chi110_chunk_005_stats : chunkStats chi110_chunk_005 =
    ⟨256, 3, (2, 12)⟩ := by decide +kernel

theorem chi110_chunk_006_stats : chunkStats chi110_chunk_006 =
    ⟨256, 10, (10, 9)⟩ := by decide +kernel

theorem chi110_chunk_007_stats : chunkStats chi110_chunk_007 =
    ⟨256, 8, (10, 5)⟩ := by decide +kernel

theorem chi110_chunk_008_stats : chunkStats chi110_chunk_008 =
    ⟨256, 10, (11, 1)⟩ := by decide +kernel

theorem chi110_chunk_009_stats : chunkStats chi110_chunk_009 =
    ⟨256, 7, (12, 8)⟩ := by decide +kernel

theorem chi110_chunk_010_stats : chunkStats chi110_chunk_010 =
    ⟨256, 4, (2, 3)⟩ := by decide +kernel

theorem chi110_chunk_011_stats : chunkStats chi110_chunk_011 =
    ⟨256, 8, (8, 12)⟩ := by decide +kernel

theorem chi110_chunk_012_stats : chunkStats chi110_chunk_012 =
    ⟨256, 12, (12, 10)⟩ := by decide +kernel

theorem chi110_chunk_013_stats : chunkStats chi110_chunk_013 =
    ⟨256, 11, (7, 6)⟩ := by decide +kernel

theorem chi110_chunk_014_stats : chunkStats chi110_chunk_014 =
    ⟨256, 6, (9, 11)⟩ := by decide +kernel

theorem chi110_chunk_015_stats : chunkStats chi110_chunk_015 =
    ⟨256, 7, (9, 2)⟩ := by decide +kernel

theorem chi110_chunk_016_stats : chunkStats chi110_chunk_016 =
    ⟨256, 3, (7, 12)⟩ := by decide +kernel

theorem chi110_chunk_017_stats : chunkStats chi110_chunk_017 =
    ⟨256, 6, (1, 10)⟩ := by decide +kernel

theorem chi110_chunk_018_stats : chunkStats chi110_chunk_018 =
    ⟨256, 8, (7, 4)⟩ := by decide +kernel

theorem chi110_chunk_019_stats : chunkStats chi110_chunk_019 =
    ⟨256, 4, (11, 5)⟩ := by decide +kernel

theorem chi110_chunk_020_stats : chunkStats chi110_chunk_020 =
    ⟨256, 7, (7, 8)⟩ := by decide +kernel

theorem chi110_chunk_021_stats : chunkStats chi110_chunk_021 =
    ⟨256, 2, (3, 10)⟩ := by decide +kernel

theorem chi110_chunk_022_stats : chunkStats chi110_chunk_022 =
    ⟨256, 2, (0, 4)⟩ := by decide +kernel

theorem chi110_chunk_023_stats : chunkStats chi110_chunk_023 =
    ⟨256, 12, (1, 1)⟩ := by decide +kernel

theorem chi110_chunk_024_stats : chunkStats chi110_chunk_024 =
    ⟨256, 7, (0, 6)⟩ := by decide +kernel

theorem chi110_chunk_025_stats : chunkStats chi110_chunk_025 =
    ⟨256, 4, (3, 5)⟩ := by decide +kernel

theorem chi110_chunk_026_stats : chunkStats chi110_chunk_026 =
    ⟨256, 7, (8, 9)⟩ := by decide +kernel

theorem chi110_chunk_027_stats : chunkStats chi110_chunk_027 =
    ⟨256, 11, (0, 7)⟩ := by decide +kernel

theorem chi110_chunk_028_stats : chunkStats chi110_chunk_028 =
    ⟨256, 11, (5, 4)⟩ := by decide +kernel

theorem chi110_chunk_029_stats : chunkStats chi110_chunk_029 =
    ⟨256, 8, (12, 10)⟩ := by decide +kernel

theorem chi110_chunk_030_stats : chunkStats chi110_chunk_030 =
    ⟨256, 7, (2, 8)⟩ := by decide +kernel

theorem chi110_chunk_031_stats : chunkStats chi110_chunk_031 =
    ⟨256, 8, (4, 0)⟩ := by decide +kernel

theorem chi110_chunk_032_stats : chunkStats chi110_chunk_032 =
    ⟨256, 11, (2, 2)⟩ := by decide +kernel

theorem chi110_chunk_033_stats : chunkStats chi110_chunk_033 =
    ⟨256, 1, (0, 2)⟩ := by decide +kernel

theorem chi110_chunk_034_stats : chunkStats chi110_chunk_034 =
    ⟨256, 11, (6, 9)⟩ := by decide +kernel

theorem chi110_chunk_035_stats : chunkStats chi110_chunk_035 =
    ⟨256, 10, (1, 0)⟩ := by decide +kernel

theorem chi110_chunk_036_stats : chunkStats chi110_chunk_036 =
    ⟨256, 1, (2, 12)⟩ := by decide +kernel

theorem chi110_chunk_037_stats : chunkStats chi110_chunk_037 =
    ⟨256, 9, (2, 5)⟩ := by decide +kernel

theorem chi110_chunk_038_stats : chunkStats chi110_chunk_038 =
    ⟨256, 11, (11, 2)⟩ := by decide +kernel

theorem chi110_chunk_039_stats : chunkStats chi110_chunk_039 =
    ⟨256, 8, (5, 11)⟩ := by decide +kernel

theorem chi110_chunk_040_stats : chunkStats chi110_chunk_040 =
    ⟨256, 11, (7, 2)⟩ := by decide +kernel

theorem chi110_chunk_041_stats : chunkStats chi110_chunk_041 =
    ⟨256, 5, (10, 8)⟩ := by decide +kernel

theorem chi110_chunk_042_stats : chunkStats chi110_chunk_042 =
    ⟨256, 4, (12, 0)⟩ := by decide +kernel

theorem chi110_chunk_043_stats : chunkStats chi110_chunk_043 =
    ⟨256, 10, (11, 12)⟩ := by decide +kernel

theorem chi110_chunk_044_stats : chunkStats chi110_chunk_044 =
    ⟨256, 4, (9, 12)⟩ := by decide +kernel

theorem chi110_chunk_045_stats : chunkStats chi110_chunk_045 =
    ⟨256, 10, (8, 10)⟩ := by decide +kernel

theorem chi110_chunk_046_stats : chunkStats chi110_chunk_046 =
    ⟨256, 8, (6, 6)⟩ := by decide +kernel

theorem chi110_chunk_047_stats : chunkStats chi110_chunk_047 =
    ⟨256, 9, (11, 10)⟩ := by decide +kernel

theorem chi110_chunk_048_stats : chunkStats chi110_chunk_048 =
    ⟨256, 5, (6, 6)⟩ := by decide +kernel

theorem chi110_chunk_049_stats : chunkStats chi110_chunk_049 =
    ⟨256, 11, (9, 11)⟩ := by decide +kernel

theorem chi110_chunk_050_stats : chunkStats chi110_chunk_050 =
    ⟨256, 5, (1, 2)⟩ := by decide +kernel

theorem chi110_chunk_051_stats : chunkStats chi110_chunk_051 =
    ⟨256, 3, (2, 4)⟩ := by decide +kernel

theorem chi110_chunk_052_stats : chunkStats chi110_chunk_052 =
    ⟨256, 2, (4, 9)⟩ := by decide +kernel

theorem chi110_chunk_053_stats : chunkStats chi110_chunk_053 =
    ⟨256, 7, (11, 12)⟩ := by decide +kernel

theorem chi110_chunk_054_stats : chunkStats chi110_chunk_054 =
    ⟨256, 2, (6, 11)⟩ := by decide +kernel

theorem chi110_chunk_055_stats : chunkStats chi110_chunk_055 =
    ⟨256, 3, (6, 1)⟩ := by decide +kernel

theorem chi110_chunk_056_stats : chunkStats chi110_chunk_056 =
    ⟨256, 4, (1, 10)⟩ := by decide +kernel

theorem chi110_chunk_057_stats : chunkStats chi110_chunk_057 =
    ⟨256, 4, (7, 11)⟩ := by decide +kernel

theorem chi110_chunk_058_stats : chunkStats chi110_chunk_058 =
    ⟨256, 4, (6, 2)⟩ := by decide +kernel

theorem chi110_chunk_059_stats : chunkStats chi110_chunk_059 =
    ⟨256, 6, (12, 10)⟩ := by decide +kernel

theorem chi110_chunk_060_stats : chunkStats chi110_chunk_060 =
    ⟨256, 8, (2, 8)⟩ := by decide +kernel

theorem chi110_chunk_061_stats : chunkStats chi110_chunk_061 =
    ⟨256, 12, (5, 11)⟩ := by decide +kernel

theorem chi110_chunk_062_stats : chunkStats chi110_chunk_062 =
    ⟨256, 3, (12, 0)⟩ := by decide +kernel

theorem chi110_chunk_063_stats : chunkStats chi110_chunk_063 =
    ⟨256, 1, (4, 2)⟩ := by decide +kernel

theorem chi110_chunk_064_stats : chunkStats chi110_chunk_064 =
    ⟨256, 1, (1, 5)⟩ := by decide +kernel

theorem chi110_chunk_065_stats : chunkStats chi110_chunk_065 =
    ⟨256, 4, (12, 3)⟩ := by decide +kernel

theorem chi110_chunk_066_stats : chunkStats chi110_chunk_066 =
    ⟨256, 10, (12, 1)⟩ := by decide +kernel

theorem chi110_chunk_067_stats : chunkStats chi110_chunk_067 =
    ⟨256, 8, (5, 1)⟩ := by decide +kernel

theorem chi110_chunk_068_stats : chunkStats chi110_chunk_068 =
    ⟨256, 12, (4, 3)⟩ := by decide +kernel

theorem chi110_chunk_069_stats : chunkStats chi110_chunk_069 =
    ⟨256, 6, (4, 12)⟩ := by decide +kernel

theorem chi110_chunk_070_stats : chunkStats chi110_chunk_070 =
    ⟨256, 6, (3, 7)⟩ := by decide +kernel

theorem chi110_chunk_071_stats : chunkStats chi110_chunk_071 =
    ⟨256, 6, (12, 0)⟩ := by decide +kernel

theorem chi110_chunk_072_stats : chunkStats chi110_chunk_072 =
    ⟨256, 11, (4, 3)⟩ := by decide +kernel

theorem chi110_chunk_073_stats : chunkStats chi110_chunk_073 =
    ⟨256, 5, (1, 0)⟩ := by decide +kernel

theorem chi110_chunk_074_stats : chunkStats chi110_chunk_074 =
    ⟨256, 2, (10, 9)⟩ := by decide +kernel

theorem chi110_chunk_075_stats : chunkStats chi110_chunk_075 =
    ⟨256, 6, (5, 7)⟩ := by decide +kernel

theorem chi110_chunk_076_stats : chunkStats chi110_chunk_076 =
    ⟨256, 4, (12, 6)⟩ := by decide +kernel

theorem chi110_chunk_077_stats : chunkStats chi110_chunk_077 =
    ⟨256, 4, (8, 5)⟩ := by decide +kernel

theorem chi110_chunk_078_stats : chunkStats chi110_chunk_078 =
    ⟨256, 7, (9, 9)⟩ := by decide +kernel

theorem chi110_chunk_079_stats : chunkStats chi110_chunk_079 =
    ⟨256, 9, (9, 12)⟩ := by decide +kernel

theorem chi110_chunk_080_stats : chunkStats chi110_chunk_080 =
    ⟨256, 3, (5, 11)⟩ := by decide +kernel

theorem chi110_chunk_081_stats : chunkStats chi110_chunk_081 =
    ⟨256, 8, (2, 9)⟩ := by decide +kernel

theorem chi110_chunk_082_stats : chunkStats chi110_chunk_082 =
    ⟨256, 8, (3, 8)⟩ := by decide +kernel

theorem chi110_chunk_083_stats : chunkStats chi110_chunk_083 =
    ⟨256, 11, (5, 3)⟩ := by decide +kernel

theorem chi110_chunk_084_stats : chunkStats chi110_chunk_084 =
    ⟨256, 12, (10, 12)⟩ := by decide +kernel

theorem chi110_chunk_085_stats : chunkStats chi110_chunk_085 =
    ⟨256, 7, (1, 8)⟩ := by decide +kernel

theorem chi110_chunk_086_stats : chunkStats chi110_chunk_086 =
    ⟨256, 3, (2, 8)⟩ := by decide +kernel

theorem chi110_chunk_087_stats : chunkStats chi110_chunk_087 =
    ⟨256, 1, (5, 9)⟩ := by decide +kernel

theorem chi110_chunk_088_stats : chunkStats chi110_chunk_088 =
    ⟨256, 5, (8, 8)⟩ := by decide +kernel

theorem chi110_chunk_089_stats : chunkStats chi110_chunk_089 =
    ⟨256, 5, (6, 10)⟩ := by decide +kernel

theorem chi110_chunk_090_stats : chunkStats chi110_chunk_090 =
    ⟨256, 2, (5, 1)⟩ := by decide +kernel

theorem chi110_chunk_091_stats : chunkStats chi110_chunk_091 =
    ⟨256, 10, (9, 0)⟩ := by decide +kernel

theorem chi110_chunk_092_stats : chunkStats chi110_chunk_092 =
    ⟨256, 10, (6, 8)⟩ := by decide +kernel

theorem chi110_chunk_093_stats : chunkStats chi110_chunk_093 =
    ⟨256, 3, (11, 12)⟩ := by decide +kernel

theorem chi110_chunk_094_stats : chunkStats chi110_chunk_094 =
    ⟨256, 3, (7, 2)⟩ := by decide +kernel

theorem chi110_chunk_095_stats : chunkStats chi110_chunk_095 =
    ⟨256, 3, (11, 4)⟩ := by decide +kernel

theorem chi110_chunk_096_stats : chunkStats chi110_chunk_096 =
    ⟨256, 3, (1, 0)⟩ := by decide +kernel

theorem chi110_chunk_097_stats : chunkStats chi110_chunk_097 =
    ⟨256, 8, (12, 6)⟩ := by decide +kernel

theorem chi110_chunk_098_stats : chunkStats chi110_chunk_098 =
    ⟨256, 6, (8, 11)⟩ := by decide +kernel

theorem chi110_chunk_099_stats : chunkStats chi110_chunk_099 =
    ⟨256, 8, (1, 10)⟩ := by decide +kernel

theorem chi110_chunk_100_stats : chunkStats chi110_chunk_100 =
    ⟨256, 11, (3, 3)⟩ := by decide +kernel

theorem chi110_chunk_101_stats : chunkStats chi110_chunk_101 =
    ⟨256, 1, (3, 10)⟩ := by decide +kernel

theorem chi110_chunk_102_stats : chunkStats chi110_chunk_102 =
    ⟨256, 2, (0, 4)⟩ := by decide +kernel

theorem chi110_chunk_103_stats : chunkStats chi110_chunk_103 =
    ⟨256, 3, (1, 8)⟩ := by decide +kernel

theorem chi110_chunk_104_stats : chunkStats chi110_chunk_104 =
    ⟨256, 2, (7, 2)⟩ := by decide +kernel

theorem chi110_chunk_105_stats : chunkStats chi110_chunk_105 =
    ⟨256, 1, (11, 9)⟩ := by decide +kernel

theorem chi110_chunk_106_stats : chunkStats chi110_chunk_106 =
    ⟨256, 6, (4, 10)⟩ := by decide +kernel

theorem chi110_chunk_107_stats : chunkStats chi110_chunk_107 =
    ⟨256, 6, (12, 8)⟩ := by decide +kernel

theorem chi110_chunk_108_stats : chunkStats chi110_chunk_108 =
    ⟨256, 2, (3, 3)⟩ := by decide +kernel

theorem chi110_chunk_109_stats : chunkStats chi110_chunk_109 =
    ⟨256, 4, (7, 8)⟩ := by decide +kernel

theorem chi110_chunk_110_stats : chunkStats chi110_chunk_110 =
    ⟨256, 6, (2, 8)⟩ := by decide +kernel

theorem chi110_chunk_111_stats : chunkStats chi110_chunk_111 =
    ⟨256, 3, (7, 6)⟩ := by decide +kernel

theorem chi110_chunk_112_stats : chunkStats chi110_chunk_112 =
    ⟨256, 9, (6, 10)⟩ := by decide +kernel

theorem chi110_chunk_113_stats : chunkStats chi110_chunk_113 =
    ⟨256, 5, (2, 9)⟩ := by decide +kernel

theorem chi110_chunk_114_stats : chunkStats chi110_chunk_114 =
    ⟨256, 2, (9, 0)⟩ := by decide +kernel

theorem chi110_chunk_115_stats : chunkStats chi110_chunk_115 =
    ⟨256, 8, (9, 6)⟩ := by decide +kernel

theorem chi110_chunk_116_stats : chunkStats chi110_chunk_116 =
    ⟨256, 10, (6, 12)⟩ := by decide +kernel

theorem chi110_chunk_117_stats : chunkStats chi110_chunk_117 =
    ⟨256, 4, (0, 11)⟩ := by decide +kernel

theorem chi110_chunk_118_stats : chunkStats chi110_chunk_118 =
    ⟨256, 8, (1, 0)⟩ := by decide +kernel

theorem chi110_chunk_119_stats : chunkStats chi110_chunk_119 =
    ⟨256, 10, (11, 11)⟩ := by decide +kernel

theorem chi110_chunk_120_stats : chunkStats chi110_chunk_120 =
    ⟨256, 11, (1, 10)⟩ := by decide +kernel

theorem chi110_chunk_121_stats : chunkStats chi110_chunk_121 =
    ⟨256, 6, (0, 6)⟩ := by decide +kernel

theorem chi110_chunk_122_stats : chunkStats chi110_chunk_122 =
    ⟨256, 4, (7, 6)⟩ := by decide +kernel

theorem chi110_chunk_123_stats : chunkStats chi110_chunk_123 =
    ⟨256, 5, (8, 1)⟩ := by decide +kernel

theorem chi110_chunk_124_stats : chunkStats chi110_chunk_124 =
    ⟨256, 1, (3, 8)⟩ := by decide +kernel

theorem chi110_chunk_125_stats : chunkStats chi110_chunk_125 =
    ⟨256, 5, (10, 2)⟩ := by decide +kernel

theorem chi110_chunk_126_stats : chunkStats chi110_chunk_126 =
    ⟨256, 2, (12, 3)⟩ := by decide +kernel

theorem chi110_chunk_127_stats : chunkStats chi110_chunk_127 =
    ⟨256, 6, (1, 7)⟩ := by decide +kernel

theorem chi110_chunk_128_stats : chunkStats chi110_chunk_128 =
    ⟨256, 3, (11, 9)⟩ := by decide +kernel

theorem chi110_chunk_129_stats : chunkStats chi110_chunk_129 =
    ⟨256, 7, (6, 10)⟩ := by decide +kernel

theorem chi110_chunk_130_stats : chunkStats chi110_chunk_130 =
    ⟨256, 9, (6, 4)⟩ := by decide +kernel

theorem chi110_chunk_131_stats : chunkStats chi110_chunk_131 =
    ⟨256, 7, (5, 2)⟩ := by decide +kernel

theorem chi110_chunk_132_stats : chunkStats chi110_chunk_132 =
    ⟨256, 12, (3, 10)⟩ := by decide +kernel

theorem chi110_chunk_133_stats : chunkStats chi110_chunk_133 =
    ⟨256, 7, (2, 11)⟩ := by decide +kernel

theorem chi110_chunk_134_stats : chunkStats chi110_chunk_134 =
    ⟨256, 3, (6, 2)⟩ := by decide +kernel

theorem chi110_chunk_135_stats : chunkStats chi110_chunk_135 =
    ⟨256, 8, (8, 7)⟩ := by decide +kernel

theorem chi110_chunk_136_stats : chunkStats chi110_chunk_136 =
    ⟨256, 7, (4, 2)⟩ := by decide +kernel

theorem chi110_chunk_137_stats : chunkStats chi110_chunk_137 =
    ⟨256, 10, (4, 1)⟩ := by decide +kernel

theorem chi110_chunk_138_stats : chunkStats chi110_chunk_138 =
    ⟨256, 10, (5, 9)⟩ := by decide +kernel

theorem chi110_chunk_139_stats : chunkStats chi110_chunk_139 =
    ⟨256, 3, (1, 6)⟩ := by decide +kernel

theorem chi110_chunk_140_stats : chunkStats chi110_chunk_140 =
    ⟨256, 5, (4, 10)⟩ := by decide +kernel

theorem chi110_chunk_141_stats : chunkStats chi110_chunk_141 =
    ⟨256, 10, (11, 0)⟩ := by decide +kernel

theorem chi110_chunk_142_stats : chunkStats chi110_chunk_142 =
    ⟨256, 8, (4, 8)⟩ := by decide +kernel

theorem chi110_chunk_143_stats : chunkStats chi110_chunk_143 =
    ⟨256, 8, (4, 3)⟩ := by decide +kernel

theorem chi110_chunk_144_stats : chunkStats chi110_chunk_144 =
    ⟨256, 2, (12, 7)⟩ := by decide +kernel

theorem chi110_chunk_145_stats : chunkStats chi110_chunk_145 =
    ⟨256, 8, (11, 6)⟩ := by decide +kernel

theorem chi110_chunk_146_stats : chunkStats chi110_chunk_146 =
    ⟨256, 2, (9, 6)⟩ := by decide +kernel

theorem chi110_chunk_147_stats : chunkStats chi110_chunk_147 =
    ⟨256, 5, (4, 11)⟩ := by decide +kernel

theorem chi110_chunk_148_stats : chunkStats chi110_chunk_148 =
    ⟨256, 7, (12, 12)⟩ := by decide +kernel

theorem chi110_chunk_149_stats : chunkStats chi110_chunk_149 =
    ⟨256, 10, (6, 8)⟩ := by decide +kernel

theorem chi110_chunk_150_stats : chunkStats chi110_chunk_150 =
    ⟨256, 4, (8, 5)⟩ := by decide +kernel

theorem chi110_chunk_151_stats : chunkStats chi110_chunk_151 =
    ⟨256, 8, (11, 0)⟩ := by decide +kernel

theorem chi110_chunk_152_stats : chunkStats chi110_chunk_152 =
    ⟨256, 5, (5, 6)⟩ := by decide +kernel

theorem chi110_chunk_153_stats : chunkStats chi110_chunk_153 =
    ⟨256, 6, (12, 8)⟩ := by decide +kernel

theorem chi110_chunk_154_stats : chunkStats chi110_chunk_154 =
    ⟨256, 5, (1, 10)⟩ := by decide +kernel

theorem chi110_chunk_155_stats : chunkStats chi110_chunk_155 =
    ⟨256, 1, (3, 0)⟩ := by decide +kernel

theorem chi110_chunk_156_stats : chunkStats chi110_chunk_156 =
    ⟨256, 10, (5, 7)⟩ := by decide +kernel

theorem chi110_chunk_157_stats : chunkStats chi110_chunk_157 =
    ⟨100, 12, (7, 1)⟩ := by decide +kernel

theorem chi101_chunk_000_stats : chunkStats chi101_chunk_000 =
    ⟨256, 2, (1, 4)⟩ := by decide +kernel

theorem chi101_chunk_001_stats : chunkStats chi101_chunk_001 =
    ⟨256, 2, (4, 8)⟩ := by decide +kernel

theorem chi101_chunk_002_stats : chunkStats chi101_chunk_002 =
    ⟨256, 6, (0, 7)⟩ := by decide +kernel

theorem chi101_chunk_003_stats : chunkStats chi101_chunk_003 =
    ⟨256, 1, (0, 3)⟩ := by decide +kernel

theorem chi101_chunk_004_stats : chunkStats chi101_chunk_004 =
    ⟨256, 6, (5, 7)⟩ := by decide +kernel

theorem chi101_chunk_005_stats : chunkStats chi101_chunk_005 =
    ⟨256, 5, (0, 7)⟩ := by decide +kernel

theorem chi101_chunk_006_stats : chunkStats chi101_chunk_006 =
    ⟨256, 7, (6, 8)⟩ := by decide +kernel

theorem chi101_chunk_007_stats : chunkStats chi101_chunk_007 =
    ⟨256, 12, (3, 12)⟩ := by decide +kernel

theorem chi101_chunk_008_stats : chunkStats chi101_chunk_008 =
    ⟨256, 2, (6, 5)⟩ := by decide +kernel

theorem chi101_chunk_009_stats : chunkStats chi101_chunk_009 =
    ⟨256, 12, (0, 5)⟩ := by decide +kernel

theorem chi101_chunk_010_stats : chunkStats chi101_chunk_010 =
    ⟨256, 2, (11, 2)⟩ := by decide +kernel

theorem chi101_chunk_011_stats : chunkStats chi101_chunk_011 =
    ⟨256, 11, (3, 1)⟩ := by decide +kernel

theorem chi101_chunk_012_stats : chunkStats chi101_chunk_012 =
    ⟨256, 3, (5, 7)⟩ := by decide +kernel

theorem chi101_chunk_013_stats : chunkStats chi101_chunk_013 =
    ⟨256, 11, (7, 4)⟩ := by decide +kernel

theorem chi101_chunk_014_stats : chunkStats chi101_chunk_014 =
    ⟨256, 6, (6, 10)⟩ := by decide +kernel

theorem chi101_chunk_015_stats : chunkStats chi101_chunk_015 =
    ⟨256, 4, (3, 0)⟩ := by decide +kernel

theorem chi101_chunk_016_stats : chunkStats chi101_chunk_016 =
    ⟨256, 8, (8, 0)⟩ := by decide +kernel

theorem chi101_chunk_017_stats : chunkStats chi101_chunk_017 =
    ⟨256, 5, (1, 10)⟩ := by decide +kernel

theorem chi101_chunk_018_stats : chunkStats chi101_chunk_018 =
    ⟨256, 1, (5, 3)⟩ := by decide +kernel

theorem chi101_chunk_019_stats : chunkStats chi101_chunk_019 =
    ⟨256, 5, (7, 11)⟩ := by decide +kernel

theorem chi101_chunk_020_stats : chunkStats chi101_chunk_020 =
    ⟨256, 10, (8, 7)⟩ := by decide +kernel

theorem chi101_chunk_021_stats : chunkStats chi101_chunk_021 =
    ⟨256, 11, (12, 11)⟩ := by decide +kernel

theorem chi101_chunk_022_stats : chunkStats chi101_chunk_022 =
    ⟨256, 2, (10, 11)⟩ := by decide +kernel

theorem chi101_chunk_023_stats : chunkStats chi101_chunk_023 =
    ⟨256, 5, (7, 2)⟩ := by decide +kernel

theorem chi101_chunk_024_stats : chunkStats chi101_chunk_024 =
    ⟨256, 5, (10, 5)⟩ := by decide +kernel

theorem chi101_chunk_025_stats : chunkStats chi101_chunk_025 =
    ⟨256, 6, (3, 12)⟩ := by decide +kernel

theorem chi101_chunk_026_stats : chunkStats chi101_chunk_026 =
    ⟨256, 5, (7, 12)⟩ := by decide +kernel

theorem chi101_chunk_027_stats : chunkStats chi101_chunk_027 =
    ⟨256, 8, (7, 12)⟩ := by decide +kernel

theorem chi101_chunk_028_stats : chunkStats chi101_chunk_028 =
    ⟨256, 10, (0, 4)⟩ := by decide +kernel

theorem chi101_chunk_029_stats : chunkStats chi101_chunk_029 =
    ⟨256, 9, (5, 12)⟩ := by decide +kernel

theorem chi101_chunk_030_stats : chunkStats chi101_chunk_030 =
    ⟨256, 5, (10, 12)⟩ := by decide +kernel

theorem chi101_chunk_031_stats : chunkStats chi101_chunk_031 =
    ⟨256, 6, (10, 8)⟩ := by decide +kernel

theorem chi101_chunk_032_stats : chunkStats chi101_chunk_032 =
    ⟨256, 9, (8, 6)⟩ := by decide +kernel

theorem chi101_chunk_033_stats : chunkStats chi101_chunk_033 =
    ⟨256, 11, (7, 4)⟩ := by decide +kernel

theorem chi101_chunk_034_stats : chunkStats chi101_chunk_034 =
    ⟨256, 10, (3, 9)⟩ := by decide +kernel

theorem chi101_chunk_035_stats : chunkStats chi101_chunk_035 =
    ⟨256, 10, (9, 7)⟩ := by decide +kernel

theorem chi101_chunk_036_stats : chunkStats chi101_chunk_036 =
    ⟨256, 12, (4, 0)⟩ := by decide +kernel

theorem chi101_chunk_037_stats : chunkStats chi101_chunk_037 =
    ⟨256, 11, (0, 10)⟩ := by decide +kernel

theorem chi101_chunk_038_stats : chunkStats chi101_chunk_038 =
    ⟨256, 4, (5, 1)⟩ := by decide +kernel

theorem chi101_chunk_039_stats : chunkStats chi101_chunk_039 =
    ⟨256, 3, (7, 0)⟩ := by decide +kernel

theorem chi101_chunk_040_stats : chunkStats chi101_chunk_040 =
    ⟨256, 9, (5, 9)⟩ := by decide +kernel

theorem chi101_chunk_041_stats : chunkStats chi101_chunk_041 =
    ⟨256, 3, (5, 4)⟩ := by decide +kernel

theorem chi101_chunk_042_stats : chunkStats chi101_chunk_042 =
    ⟨256, 3, (4, 3)⟩ := by decide +kernel

theorem chi101_chunk_043_stats : chunkStats chi101_chunk_043 =
    ⟨256, 7, (6, 5)⟩ := by decide +kernel

theorem chi101_chunk_044_stats : chunkStats chi101_chunk_044 =
    ⟨256, 5, (5, 1)⟩ := by decide +kernel

theorem chi101_chunk_045_stats : chunkStats chi101_chunk_045 =
    ⟨256, 3, (4, 9)⟩ := by decide +kernel

theorem chi101_chunk_046_stats : chunkStats chi101_chunk_046 =
    ⟨256, 10, (1, 0)⟩ := by decide +kernel

theorem chi101_chunk_047_stats : chunkStats chi101_chunk_047 =
    ⟨256, 8, (6, 7)⟩ := by decide +kernel

theorem chi101_chunk_048_stats : chunkStats chi101_chunk_048 =
    ⟨256, 12, (2, 6)⟩ := by decide +kernel

theorem chi101_chunk_049_stats : chunkStats chi101_chunk_049 =
    ⟨256, 5, (8, 10)⟩ := by decide +kernel

theorem chi101_chunk_050_stats : chunkStats chi101_chunk_050 =
    ⟨256, 2, (6, 12)⟩ := by decide +kernel

theorem chi101_chunk_051_stats : chunkStats chi101_chunk_051 =
    ⟨256, 12, (9, 5)⟩ := by decide +kernel

theorem chi101_chunk_052_stats : chunkStats chi101_chunk_052 =
    ⟨256, 6, (4, 8)⟩ := by decide +kernel

theorem chi101_chunk_053_stats : chunkStats chi101_chunk_053 =
    ⟨256, 4, (3, 1)⟩ := by decide +kernel

theorem chi101_chunk_054_stats : chunkStats chi101_chunk_054 =
    ⟨256, 2, (0, 4)⟩ := by decide +kernel

theorem chi101_chunk_055_stats : chunkStats chi101_chunk_055 =
    ⟨256, 5, (10, 0)⟩ := by decide +kernel

theorem chi101_chunk_056_stats : chunkStats chi101_chunk_056 =
    ⟨256, 9, (11, 8)⟩ := by decide +kernel

theorem chi101_chunk_057_stats : chunkStats chi101_chunk_057 =
    ⟨256, 1, (3, 1)⟩ := by decide +kernel

theorem chi101_chunk_058_stats : chunkStats chi101_chunk_058 =
    ⟨256, 8, (3, 11)⟩ := by decide +kernel

theorem chi101_chunk_059_stats : chunkStats chi101_chunk_059 =
    ⟨256, 6, (7, 9)⟩ := by decide +kernel

theorem chi101_chunk_060_stats : chunkStats chi101_chunk_060 =
    ⟨256, 5, (8, 3)⟩ := by decide +kernel

theorem chi101_chunk_061_stats : chunkStats chi101_chunk_061 =
    ⟨256, 11, (2, 11)⟩ := by decide +kernel

theorem chi101_chunk_062_stats : chunkStats chi101_chunk_062 =
    ⟨256, 1, (3, 4)⟩ := by decide +kernel

theorem chi101_chunk_063_stats : chunkStats chi101_chunk_063 =
    ⟨256, 5, (5, 5)⟩ := by decide +kernel

theorem chi101_chunk_064_stats : chunkStats chi101_chunk_064 =
    ⟨256, 7, (9, 10)⟩ := by decide +kernel

theorem chi101_chunk_065_stats : chunkStats chi101_chunk_065 =
    ⟨256, 8, (5, 5)⟩ := by decide +kernel

theorem chi101_chunk_066_stats : chunkStats chi101_chunk_066 =
    ⟨256, 7, (4, 6)⟩ := by decide +kernel

theorem chi101_chunk_067_stats : chunkStats chi101_chunk_067 =
    ⟨256, 2, (2, 5)⟩ := by decide +kernel

theorem chi101_chunk_068_stats : chunkStats chi101_chunk_068 =
    ⟨256, 6, (10, 7)⟩ := by decide +kernel

theorem chi101_chunk_069_stats : chunkStats chi101_chunk_069 =
    ⟨256, 9, (2, 7)⟩ := by decide +kernel

theorem chi101_chunk_070_stats : chunkStats chi101_chunk_070 =
    ⟨256, 1, (11, 4)⟩ := by decide +kernel

theorem chi101_chunk_071_stats : chunkStats chi101_chunk_071 =
    ⟨256, 3, (1, 6)⟩ := by decide +kernel

theorem chi101_chunk_072_stats : chunkStats chi101_chunk_072 =
    ⟨256, 6, (9, 6)⟩ := by decide +kernel

theorem chi101_chunk_073_stats : chunkStats chi101_chunk_073 =
    ⟨256, 4, (8, 3)⟩ := by decide +kernel

theorem chi101_chunk_074_stats : chunkStats chi101_chunk_074 =
    ⟨256, 8, (1, 5)⟩ := by decide +kernel

theorem chi101_chunk_075_stats : chunkStats chi101_chunk_075 =
    ⟨256, 2, (5, 9)⟩ := by decide +kernel

theorem chi101_chunk_076_stats : chunkStats chi101_chunk_076 =
    ⟨256, 3, (4, 4)⟩ := by decide +kernel

theorem chi101_chunk_077_stats : chunkStats chi101_chunk_077 =
    ⟨256, 2, (9, 8)⟩ := by decide +kernel

theorem chi101_chunk_078_stats : chunkStats chi101_chunk_078 =
    ⟨256, 4, (3, 0)⟩ := by decide +kernel

theorem chi101_chunk_079_stats : chunkStats chi101_chunk_079 =
    ⟨256, 10, (6, 6)⟩ := by decide +kernel

theorem chi101_chunk_080_stats : chunkStats chi101_chunk_080 =
    ⟨256, 3, (11, 10)⟩ := by decide +kernel

theorem chi101_chunk_081_stats : chunkStats chi101_chunk_081 =
    ⟨256, 5, (8, 7)⟩ := by decide +kernel

theorem chi101_chunk_082_stats : chunkStats chi101_chunk_082 =
    ⟨256, 12, (0, 5)⟩ := by decide +kernel

theorem chi101_chunk_083_stats : chunkStats chi101_chunk_083 =
    ⟨256, 1, (8, 12)⟩ := by decide +kernel

theorem chi101_chunk_084_stats : chunkStats chi101_chunk_084 =
    ⟨256, 3, (6, 4)⟩ := by decide +kernel

theorem chi101_chunk_085_stats : chunkStats chi101_chunk_085 =
    ⟨256, 10, (8, 5)⟩ := by decide +kernel

theorem chi101_chunk_086_stats : chunkStats chi101_chunk_086 =
    ⟨256, 12, (7, 8)⟩ := by decide +kernel

theorem chi101_chunk_087_stats : chunkStats chi101_chunk_087 =
    ⟨256, 11, (10, 5)⟩ := by decide +kernel

theorem chi101_chunk_088_stats : chunkStats chi101_chunk_088 =
    ⟨256, 4, (4, 4)⟩ := by decide +kernel

theorem chi101_chunk_089_stats : chunkStats chi101_chunk_089 =
    ⟨256, 12, (1, 9)⟩ := by decide +kernel

theorem chi101_chunk_090_stats : chunkStats chi101_chunk_090 =
    ⟨256, 5, (9, 8)⟩ := by decide +kernel

theorem chi101_chunk_091_stats : chunkStats chi101_chunk_091 =
    ⟨256, 10, (3, 8)⟩ := by decide +kernel

theorem chi101_chunk_092_stats : chunkStats chi101_chunk_092 =
    ⟨256, 12, (4, 1)⟩ := by decide +kernel

theorem chi101_chunk_093_stats : chunkStats chi101_chunk_093 =
    ⟨256, 2, (6, 8)⟩ := by decide +kernel

theorem chi101_chunk_094_stats : chunkStats chi101_chunk_094 =
    ⟨256, 6, (9, 7)⟩ := by decide +kernel

theorem chi101_chunk_095_stats : chunkStats chi101_chunk_095 =
    ⟨256, 9, (11, 7)⟩ := by decide +kernel

theorem chi101_chunk_096_stats : chunkStats chi101_chunk_096 =
    ⟨256, 12, (5, 8)⟩ := by decide +kernel

theorem chi101_chunk_097_stats : chunkStats chi101_chunk_097 =
    ⟨256, 8, (12, 6)⟩ := by decide +kernel

theorem chi101_chunk_098_stats : chunkStats chi101_chunk_098 =
    ⟨256, 3, (2, 4)⟩ := by decide +kernel

theorem chi101_chunk_099_stats : chunkStats chi101_chunk_099 =
    ⟨256, 9, (10, 12)⟩ := by decide +kernel

theorem chi101_chunk_100_stats : chunkStats chi101_chunk_100 =
    ⟨256, 1, (6, 7)⟩ := by decide +kernel

theorem chi101_chunk_101_stats : chunkStats chi101_chunk_101 =
    ⟨256, 1, (7, 12)⟩ := by decide +kernel

theorem chi101_chunk_102_stats : chunkStats chi101_chunk_102 =
    ⟨256, 11, (6, 8)⟩ := by decide +kernel

theorem chi101_chunk_103_stats : chunkStats chi101_chunk_103 =
    ⟨256, 7, (3, 8)⟩ := by decide +kernel

theorem chi101_chunk_104_stats : chunkStats chi101_chunk_104 =
    ⟨256, 4, (7, 7)⟩ := by decide +kernel

theorem chi101_chunk_105_stats : chunkStats chi101_chunk_105 =
    ⟨256, 4, (2, 8)⟩ := by decide +kernel

theorem chi101_chunk_106_stats : chunkStats chi101_chunk_106 =
    ⟨256, 2, (4, 5)⟩ := by decide +kernel

theorem chi101_chunk_107_stats : chunkStats chi101_chunk_107 =
    ⟨256, 11, (9, 6)⟩ := by decide +kernel

theorem chi101_chunk_108_stats : chunkStats chi101_chunk_108 =
    ⟨256, 8, (6, 1)⟩ := by decide +kernel

theorem chi101_chunk_109_stats : chunkStats chi101_chunk_109 =
    ⟨256, 11, (4, 12)⟩ := by decide +kernel

theorem chi101_chunk_110_stats : chunkStats chi101_chunk_110 =
    ⟨256, 7, (6, 0)⟩ := by decide +kernel

theorem chi101_chunk_111_stats : chunkStats chi101_chunk_111 =
    ⟨256, 10, (4, 4)⟩ := by decide +kernel

theorem chi101_chunk_112_stats : chunkStats chi101_chunk_112 =
    ⟨256, 9, (12, 4)⟩ := by decide +kernel

theorem chi101_chunk_113_stats : chunkStats chi101_chunk_113 =
    ⟨256, 8, (3, 1)⟩ := by decide +kernel

theorem chi101_chunk_114_stats : chunkStats chi101_chunk_114 =
    ⟨256, 12, (9, 6)⟩ := by decide +kernel

theorem chi101_chunk_115_stats : chunkStats chi101_chunk_115 =
    ⟨256, 5, (12, 11)⟩ := by decide +kernel

theorem chi101_chunk_116_stats : chunkStats chi101_chunk_116 =
    ⟨256, 6, (9, 5)⟩ := by decide +kernel

theorem chi101_chunk_117_stats : chunkStats chi101_chunk_117 =
    ⟨256, 9, (7, 2)⟩ := by decide +kernel

theorem chi101_chunk_118_stats : chunkStats chi101_chunk_118 =
    ⟨256, 1, (0, 6)⟩ := by decide +kernel

theorem chi101_chunk_119_stats : chunkStats chi101_chunk_119 =
    ⟨256, 5, (4, 11)⟩ := by decide +kernel

theorem chi101_chunk_120_stats : chunkStats chi101_chunk_120 =
    ⟨256, 5, (3, 4)⟩ := by decide +kernel

theorem chi101_chunk_121_stats : chunkStats chi101_chunk_121 =
    ⟨256, 6, (2, 11)⟩ := by decide +kernel

theorem chi101_chunk_122_stats : chunkStats chi101_chunk_122 =
    ⟨256, 10, (5, 0)⟩ := by decide +kernel

theorem chi101_chunk_123_stats : chunkStats chi101_chunk_123 =
    ⟨256, 1, (4, 9)⟩ := by decide +kernel

theorem chi101_chunk_124_stats : chunkStats chi101_chunk_124 =
    ⟨256, 5, (4, 7)⟩ := by decide +kernel

theorem chi101_chunk_125_stats : chunkStats chi101_chunk_125 =
    ⟨256, 2, (8, 8)⟩ := by decide +kernel

theorem chi101_chunk_126_stats : chunkStats chi101_chunk_126 =
    ⟨256, 3, (10, 5)⟩ := by decide +kernel

theorem chi101_chunk_127_stats : chunkStats chi101_chunk_127 =
    ⟨256, 9, (1, 11)⟩ := by decide +kernel

theorem chi101_chunk_128_stats : chunkStats chi101_chunk_128 =
    ⟨256, 2, (9, 3)⟩ := by decide +kernel

theorem chi101_chunk_129_stats : chunkStats chi101_chunk_129 =
    ⟨256, 12, (8, 5)⟩ := by decide +kernel

theorem chi101_chunk_130_stats : chunkStats chi101_chunk_130 =
    ⟨256, 9, (0, 4)⟩ := by decide +kernel

theorem chi101_chunk_131_stats : chunkStats chi101_chunk_131 =
    ⟨256, 4, (7, 12)⟩ := by decide +kernel

theorem chi101_chunk_132_stats : chunkStats chi101_chunk_132 =
    ⟨256, 7, (7, 1)⟩ := by decide +kernel

theorem chi101_chunk_133_stats : chunkStats chi101_chunk_133 =
    ⟨256, 11, (8, 11)⟩ := by decide +kernel

theorem chi101_chunk_134_stats : chunkStats chi101_chunk_134 =
    ⟨256, 9, (1, 10)⟩ := by decide +kernel

theorem chi101_chunk_135_stats : chunkStats chi101_chunk_135 =
    ⟨256, 9, (5, 0)⟩ := by decide +kernel

theorem chi101_chunk_136_stats : chunkStats chi101_chunk_136 =
    ⟨256, 4, (10, 7)⟩ := by decide +kernel

theorem chi101_chunk_137_stats : chunkStats chi101_chunk_137 =
    ⟨256, 11, (7, 8)⟩ := by decide +kernel

theorem chi101_chunk_138_stats : chunkStats chi101_chunk_138 =
    ⟨256, 8, (8, 6)⟩ := by decide +kernel

theorem chi101_chunk_139_stats : chunkStats chi101_chunk_139 =
    ⟨256, 7, (0, 9)⟩ := by decide +kernel

theorem chi101_chunk_140_stats : chunkStats chi101_chunk_140 =
    ⟨256, 7, (6, 5)⟩ := by decide +kernel

theorem chi101_chunk_141_stats : chunkStats chi101_chunk_141 =
    ⟨256, 5, (10, 8)⟩ := by decide +kernel

theorem chi101_chunk_142_stats : chunkStats chi101_chunk_142 =
    ⟨256, 7, (11, 7)⟩ := by decide +kernel

theorem chi101_chunk_143_stats : chunkStats chi101_chunk_143 =
    ⟨256, 12, (3, 0)⟩ := by decide +kernel

theorem chi101_chunk_144_stats : chunkStats chi101_chunk_144 =
    ⟨256, 6, (4, 1)⟩ := by decide +kernel

theorem chi101_chunk_145_stats : chunkStats chi101_chunk_145 =
    ⟨256, 6, (6, 1)⟩ := by decide +kernel

theorem chi101_chunk_146_stats : chunkStats chi101_chunk_146 =
    ⟨256, 1, (3, 12)⟩ := by decide +kernel

theorem chi101_chunk_147_stats : chunkStats chi101_chunk_147 =
    ⟨256, 12, (4, 12)⟩ := by decide +kernel

theorem chi101_chunk_148_stats : chunkStats chi101_chunk_148 =
    ⟨256, 10, (9, 9)⟩ := by decide +kernel

theorem chi101_chunk_149_stats : chunkStats chi101_chunk_149 =
    ⟨256, 9, (7, 9)⟩ := by decide +kernel

theorem chi101_chunk_150_stats : chunkStats chi101_chunk_150 =
    ⟨256, 12, (2, 10)⟩ := by decide +kernel

theorem chi101_chunk_151_stats : chunkStats chi101_chunk_151 =
    ⟨256, 2, (3, 12)⟩ := by decide +kernel

theorem chi101_chunk_152_stats : chunkStats chi101_chunk_152 =
    ⟨256, 1, (4, 12)⟩ := by decide +kernel

theorem chi101_chunk_153_stats : chunkStats chi101_chunk_153 =
    ⟨256, 9, (4, 12)⟩ := by decide +kernel

theorem chi101_chunk_154_stats : chunkStats chi101_chunk_154 =
    ⟨256, 10, (0, 7)⟩ := by decide +kernel

theorem chi101_chunk_155_stats : chunkStats chi101_chunk_155 =
    ⟨256, 10, (7, 6)⟩ := by decide +kernel

theorem chi101_chunk_156_stats : chunkStats chi101_chunk_156 =
    ⟨256, 4, (11, 11)⟩ := by decide +kernel

theorem chi101_chunk_157_stats : chunkStats chi101_chunk_157 =
    ⟨10, 1, (0, 6)⟩ := by decide +kernel

/-- Kernel evaluation of the actual source chunks, staged by source chunk. -/
theorem chi110_stats : chunksStats chi110_chunks = ⟨40292, 12, (5, 9)⟩ := by
  rw [chi110_chunks]
  simp only [chunksStats, chi110_chunk_000_stats, chi110_chunk_001_stats, chi110_chunk_002_stats, chi110_chunk_003_stats, chi110_chunk_004_stats, chi110_chunk_005_stats, chi110_chunk_006_stats, chi110_chunk_007_stats, chi110_chunk_008_stats, chi110_chunk_009_stats, chi110_chunk_010_stats, chi110_chunk_011_stats, chi110_chunk_012_stats, chi110_chunk_013_stats, chi110_chunk_014_stats, chi110_chunk_015_stats, chi110_chunk_016_stats, chi110_chunk_017_stats, chi110_chunk_018_stats, chi110_chunk_019_stats, chi110_chunk_020_stats, chi110_chunk_021_stats, chi110_chunk_022_stats, chi110_chunk_023_stats, chi110_chunk_024_stats, chi110_chunk_025_stats, chi110_chunk_026_stats, chi110_chunk_027_stats, chi110_chunk_028_stats, chi110_chunk_029_stats, chi110_chunk_030_stats, chi110_chunk_031_stats, chi110_chunk_032_stats, chi110_chunk_033_stats, chi110_chunk_034_stats, chi110_chunk_035_stats, chi110_chunk_036_stats, chi110_chunk_037_stats, chi110_chunk_038_stats, chi110_chunk_039_stats, chi110_chunk_040_stats, chi110_chunk_041_stats, chi110_chunk_042_stats, chi110_chunk_043_stats, chi110_chunk_044_stats, chi110_chunk_045_stats, chi110_chunk_046_stats, chi110_chunk_047_stats, chi110_chunk_048_stats, chi110_chunk_049_stats, chi110_chunk_050_stats, chi110_chunk_051_stats, chi110_chunk_052_stats, chi110_chunk_053_stats, chi110_chunk_054_stats, chi110_chunk_055_stats, chi110_chunk_056_stats, chi110_chunk_057_stats, chi110_chunk_058_stats, chi110_chunk_059_stats, chi110_chunk_060_stats, chi110_chunk_061_stats, chi110_chunk_062_stats, chi110_chunk_063_stats, chi110_chunk_064_stats, chi110_chunk_065_stats, chi110_chunk_066_stats, chi110_chunk_067_stats, chi110_chunk_068_stats, chi110_chunk_069_stats, chi110_chunk_070_stats, chi110_chunk_071_stats, chi110_chunk_072_stats, chi110_chunk_073_stats, chi110_chunk_074_stats, chi110_chunk_075_stats, chi110_chunk_076_stats, chi110_chunk_077_stats, chi110_chunk_078_stats, chi110_chunk_079_stats, chi110_chunk_080_stats, chi110_chunk_081_stats, chi110_chunk_082_stats, chi110_chunk_083_stats, chi110_chunk_084_stats, chi110_chunk_085_stats, chi110_chunk_086_stats, chi110_chunk_087_stats, chi110_chunk_088_stats, chi110_chunk_089_stats, chi110_chunk_090_stats, chi110_chunk_091_stats, chi110_chunk_092_stats, chi110_chunk_093_stats, chi110_chunk_094_stats, chi110_chunk_095_stats, chi110_chunk_096_stats, chi110_chunk_097_stats, chi110_chunk_098_stats, chi110_chunk_099_stats, chi110_chunk_100_stats, chi110_chunk_101_stats, chi110_chunk_102_stats, chi110_chunk_103_stats, chi110_chunk_104_stats, chi110_chunk_105_stats, chi110_chunk_106_stats, chi110_chunk_107_stats, chi110_chunk_108_stats, chi110_chunk_109_stats, chi110_chunk_110_stats, chi110_chunk_111_stats, chi110_chunk_112_stats, chi110_chunk_113_stats, chi110_chunk_114_stats, chi110_chunk_115_stats, chi110_chunk_116_stats, chi110_chunk_117_stats, chi110_chunk_118_stats, chi110_chunk_119_stats, chi110_chunk_120_stats, chi110_chunk_121_stats, chi110_chunk_122_stats, chi110_chunk_123_stats, chi110_chunk_124_stats, chi110_chunk_125_stats, chi110_chunk_126_stats, chi110_chunk_127_stats, chi110_chunk_128_stats, chi110_chunk_129_stats, chi110_chunk_130_stats, chi110_chunk_131_stats, chi110_chunk_132_stats, chi110_chunk_133_stats, chi110_chunk_134_stats, chi110_chunk_135_stats, chi110_chunk_136_stats, chi110_chunk_137_stats, chi110_chunk_138_stats, chi110_chunk_139_stats, chi110_chunk_140_stats, chi110_chunk_141_stats, chi110_chunk_142_stats, chi110_chunk_143_stats, chi110_chunk_144_stats, chi110_chunk_145_stats, chi110_chunk_146_stats, chi110_chunk_147_stats, chi110_chunk_148_stats, chi110_chunk_149_stats, chi110_chunk_150_stats, chi110_chunk_151_stats, chi110_chunk_152_stats, chi110_chunk_153_stats, chi110_chunk_154_stats, chi110_chunk_155_stats, chi110_chunk_156_stats, chi110_chunk_157_stats]
  decide

/-- Kernel evaluation of the actual source chunks, staged by source chunk. -/
theorem chi101_stats : chunksStats chi101_chunks = ⟨40202, 10, (11, 8)⟩ := by
  rw [chi101_chunks]
  simp only [chunksStats, chi101_chunk_000_stats, chi101_chunk_001_stats, chi101_chunk_002_stats, chi101_chunk_003_stats, chi101_chunk_004_stats, chi101_chunk_005_stats, chi101_chunk_006_stats, chi101_chunk_007_stats, chi101_chunk_008_stats, chi101_chunk_009_stats, chi101_chunk_010_stats, chi101_chunk_011_stats, chi101_chunk_012_stats, chi101_chunk_013_stats, chi101_chunk_014_stats, chi101_chunk_015_stats, chi101_chunk_016_stats, chi101_chunk_017_stats, chi101_chunk_018_stats, chi101_chunk_019_stats, chi101_chunk_020_stats, chi101_chunk_021_stats, chi101_chunk_022_stats, chi101_chunk_023_stats, chi101_chunk_024_stats, chi101_chunk_025_stats, chi101_chunk_026_stats, chi101_chunk_027_stats, chi101_chunk_028_stats, chi101_chunk_029_stats, chi101_chunk_030_stats, chi101_chunk_031_stats, chi101_chunk_032_stats, chi101_chunk_033_stats, chi101_chunk_034_stats, chi101_chunk_035_stats, chi101_chunk_036_stats, chi101_chunk_037_stats, chi101_chunk_038_stats, chi101_chunk_039_stats, chi101_chunk_040_stats, chi101_chunk_041_stats, chi101_chunk_042_stats, chi101_chunk_043_stats, chi101_chunk_044_stats, chi101_chunk_045_stats, chi101_chunk_046_stats, chi101_chunk_047_stats, chi101_chunk_048_stats, chi101_chunk_049_stats, chi101_chunk_050_stats, chi101_chunk_051_stats, chi101_chunk_052_stats, chi101_chunk_053_stats, chi101_chunk_054_stats, chi101_chunk_055_stats, chi101_chunk_056_stats, chi101_chunk_057_stats, chi101_chunk_058_stats, chi101_chunk_059_stats, chi101_chunk_060_stats, chi101_chunk_061_stats, chi101_chunk_062_stats, chi101_chunk_063_stats, chi101_chunk_064_stats, chi101_chunk_065_stats, chi101_chunk_066_stats, chi101_chunk_067_stats, chi101_chunk_068_stats, chi101_chunk_069_stats, chi101_chunk_070_stats, chi101_chunk_071_stats, chi101_chunk_072_stats, chi101_chunk_073_stats, chi101_chunk_074_stats, chi101_chunk_075_stats, chi101_chunk_076_stats, chi101_chunk_077_stats, chi101_chunk_078_stats, chi101_chunk_079_stats, chi101_chunk_080_stats, chi101_chunk_081_stats, chi101_chunk_082_stats, chi101_chunk_083_stats, chi101_chunk_084_stats, chi101_chunk_085_stats, chi101_chunk_086_stats, chi101_chunk_087_stats, chi101_chunk_088_stats, chi101_chunk_089_stats, chi101_chunk_090_stats, chi101_chunk_091_stats, chi101_chunk_092_stats, chi101_chunk_093_stats, chi101_chunk_094_stats, chi101_chunk_095_stats, chi101_chunk_096_stats, chi101_chunk_097_stats, chi101_chunk_098_stats, chi101_chunk_099_stats, chi101_chunk_100_stats, chi101_chunk_101_stats, chi101_chunk_102_stats, chi101_chunk_103_stats, chi101_chunk_104_stats, chi101_chunk_105_stats, chi101_chunk_106_stats, chi101_chunk_107_stats, chi101_chunk_108_stats, chi101_chunk_109_stats, chi101_chunk_110_stats, chi101_chunk_111_stats, chi101_chunk_112_stats, chi101_chunk_113_stats, chi101_chunk_114_stats, chi101_chunk_115_stats, chi101_chunk_116_stats, chi101_chunk_117_stats, chi101_chunk_118_stats, chi101_chunk_119_stats, chi101_chunk_120_stats, chi101_chunk_121_stats, chi101_chunk_122_stats, chi101_chunk_123_stats, chi101_chunk_124_stats, chi101_chunk_125_stats, chi101_chunk_126_stats, chi101_chunk_127_stats, chi101_chunk_128_stats, chi101_chunk_129_stats, chi101_chunk_130_stats, chi101_chunk_131_stats, chi101_chunk_132_stats, chi101_chunk_133_stats, chi101_chunk_134_stats, chi101_chunk_135_stats, chi101_chunk_136_stats, chi101_chunk_137_stats, chi101_chunk_138_stats, chi101_chunk_139_stats, chi101_chunk_140_stats, chi101_chunk_141_stats, chi101_chunk_142_stats, chi101_chunk_143_stats, chi101_chunk_144_stats, chi101_chunk_145_stats, chi101_chunk_146_stats, chi101_chunk_147_stats, chi101_chunk_148_stats, chi101_chunk_149_stats, chi101_chunk_150_stats, chi101_chunk_151_stats, chi101_chunk_152_stats, chi101_chunk_153_stats, chi101_chunk_154_stats, chi101_chunk_155_stats, chi101_chunk_156_stats, chi101_chunk_157_stats]
  decide

#print axioms chi110_stats
#print axioms chi101_stats
end Elkies28.ThirteenLocalSquares
