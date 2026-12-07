import P17SolRoot13

open NumberField
open Elkies28.K28KummerWitnessData
namespace SeventeenCertificate.Sol.Root13
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/- Evaluate only original source chunks, never a generator-provided copy of the rows. -/
private lemma chi110_chunk_000_length : chi110_chunk_000.length = 256 := by decide +kernel
private lemma chi110_chunk_000_sum : rowSum rowExp chi110_chunk_000 = 1057 := by decide +kernel
private lemma chi110_chunk_000_residue : rowResidue rowDigit chi110_chunk_000 = 15 := by decide +kernel
private lemma chi110_chunk_001_length : chi110_chunk_001.length = 256 := by decide +kernel
private lemma chi110_chunk_001_sum : rowSum rowExp chi110_chunk_001 = 1047 := by decide +kernel
private lemma chi110_chunk_001_residue : rowResidue rowDigit chi110_chunk_001 = 5 := by decide +kernel
private lemma chi110_chunk_002_length : chi110_chunk_002.length = 256 := by decide +kernel
private lemma chi110_chunk_002_sum : rowSum rowExp chi110_chunk_002 = 1058 := by decide +kernel
private lemma chi110_chunk_002_residue : rowResidue rowDigit chi110_chunk_002 = 8 := by decide +kernel
private lemma chi110_chunk_003_length : chi110_chunk_003.length = 256 := by decide +kernel
private lemma chi110_chunk_003_sum : rowSum rowExp chi110_chunk_003 = 1050 := by decide +kernel
private lemma chi110_chunk_003_residue : rowResidue rowDigit chi110_chunk_003 = 9 := by decide +kernel
private lemma chi110_chunk_004_length : chi110_chunk_004.length = 256 := by decide +kernel
private lemma chi110_chunk_004_sum : rowSum rowExp chi110_chunk_004 = 1054 := by decide +kernel
private lemma chi110_chunk_004_residue : rowResidue rowDigit chi110_chunk_004 = 1 := by decide +kernel
private lemma chi110_chunk_005_length : chi110_chunk_005.length = 256 := by decide +kernel
private lemma chi110_chunk_005_sum : rowSum rowExp chi110_chunk_005 = 1048 := by decide +kernel
private lemma chi110_chunk_005_residue : rowResidue rowDigit chi110_chunk_005 = 16 := by decide +kernel
private lemma chi110_chunk_006_length : chi110_chunk_006.length = 256 := by decide +kernel
private lemma chi110_chunk_006_sum : rowSum rowExp chi110_chunk_006 = 1052 := by decide +kernel
private lemma chi110_chunk_006_residue : rowResidue rowDigit chi110_chunk_006 = 1 := by decide +kernel
private lemma chi110_chunk_007_length : chi110_chunk_007.length = 256 := by decide +kernel
private lemma chi110_chunk_007_sum : rowSum rowExp chi110_chunk_007 = 1056 := by decide +kernel
private lemma chi110_chunk_007_residue : rowResidue rowDigit chi110_chunk_007 = 9 := by decide +kernel
private lemma chi110_chunk_008_length : chi110_chunk_008.length = 256 := by decide +kernel
private lemma chi110_chunk_008_sum : rowSum rowExp chi110_chunk_008 = 1061 := by decide +kernel
private lemma chi110_chunk_008_residue : rowResidue rowDigit chi110_chunk_008 = 3 := by decide +kernel
private lemma chi110_chunk_009_length : chi110_chunk_009.length = 256 := by decide +kernel
private lemma chi110_chunk_009_sum : rowSum rowExp chi110_chunk_009 = 1052 := by decide +kernel
private lemma chi110_chunk_009_residue : rowResidue rowDigit chi110_chunk_009 = 15 := by decide +kernel
private lemma chi110_chunk_010_length : chi110_chunk_010.length = 256 := by decide +kernel
private lemma chi110_chunk_010_sum : rowSum rowExp chi110_chunk_010 = 1050 := by decide +kernel
private lemma chi110_chunk_010_residue : rowResidue rowDigit chi110_chunk_010 = 16 := by decide +kernel
private lemma chi110_chunk_011_length : chi110_chunk_011.length = 256 := by decide +kernel
private lemma chi110_chunk_011_sum : rowSum rowExp chi110_chunk_011 = 1047 := by decide +kernel
private lemma chi110_chunk_011_residue : rowResidue rowDigit chi110_chunk_011 = 9 := by decide +kernel
private lemma chi110_chunk_012_length : chi110_chunk_012.length = 256 := by decide +kernel
private lemma chi110_chunk_012_sum : rowSum rowExp chi110_chunk_012 = 1045 := by decide +kernel
private lemma chi110_chunk_012_residue : rowResidue rowDigit chi110_chunk_012 = 9 := by decide +kernel
private lemma chi110_chunk_013_length : chi110_chunk_013.length = 256 := by decide +kernel
private lemma chi110_chunk_013_sum : rowSum rowExp chi110_chunk_013 = 1060 := by decide +kernel
private lemma chi110_chunk_013_residue : rowResidue rowDigit chi110_chunk_013 = 16 := by decide +kernel
private lemma chi110_chunk_014_length : chi110_chunk_014.length = 256 := by decide +kernel
private lemma chi110_chunk_014_sum : rowSum rowExp chi110_chunk_014 = 1061 := by decide +kernel
private lemma chi110_chunk_014_residue : rowResidue rowDigit chi110_chunk_014 = 3 := by decide +kernel
private lemma chi110_chunk_015_length : chi110_chunk_015.length = 256 := by decide +kernel
private lemma chi110_chunk_015_sum : rowSum rowExp chi110_chunk_015 = 1048 := by decide +kernel
private lemma chi110_chunk_015_residue : rowResidue rowDigit chi110_chunk_015 = 2 := by decide +kernel
private lemma chi110_chunk_016_length : chi110_chunk_016.length = 256 := by decide +kernel
private lemma chi110_chunk_016_sum : rowSum rowExp chi110_chunk_016 = 1044 := by decide +kernel
private lemma chi110_chunk_016_residue : rowResidue rowDigit chi110_chunk_016 = 5 := by decide +kernel
private lemma chi110_chunk_017_length : chi110_chunk_017.length = 256 := by decide +kernel
private lemma chi110_chunk_017_sum : rowSum rowExp chi110_chunk_017 = 1048 := by decide +kernel
private lemma chi110_chunk_017_residue : rowResidue rowDigit chi110_chunk_017 = 5 := by decide +kernel
private lemma chi110_chunk_018_length : chi110_chunk_018.length = 256 := by decide +kernel
private lemma chi110_chunk_018_sum : rowSum rowExp chi110_chunk_018 = 1048 := by decide +kernel
private lemma chi110_chunk_018_residue : rowResidue rowDigit chi110_chunk_018 = 13 := by decide +kernel
private lemma chi110_chunk_019_length : chi110_chunk_019.length = 256 := by decide +kernel
private lemma chi110_chunk_019_sum : rowSum rowExp chi110_chunk_019 = 1052 := by decide +kernel
private lemma chi110_chunk_019_residue : rowResidue rowDigit chi110_chunk_019 = 1 := by decide +kernel
private lemma chi110_chunk_020_length : chi110_chunk_020.length = 256 := by decide +kernel
private lemma chi110_chunk_020_sum : rowSum rowExp chi110_chunk_020 = 1054 := by decide +kernel
private lemma chi110_chunk_020_residue : rowResidue rowDigit chi110_chunk_020 = 11 := by decide +kernel
private lemma chi110_chunk_021_length : chi110_chunk_021.length = 256 := by decide +kernel
private lemma chi110_chunk_021_sum : rowSum rowExp chi110_chunk_021 = 1057 := by decide +kernel
private lemma chi110_chunk_021_residue : rowResidue rowDigit chi110_chunk_021 = 6 := by decide +kernel
private lemma chi110_chunk_022_length : chi110_chunk_022.length = 256 := by decide +kernel
private lemma chi110_chunk_022_sum : rowSum rowExp chi110_chunk_022 = 1050 := by decide +kernel
private lemma chi110_chunk_022_residue : rowResidue rowDigit chi110_chunk_022 = 13 := by decide +kernel
private lemma chi110_chunk_023_length : chi110_chunk_023.length = 256 := by decide +kernel
private lemma chi110_chunk_023_sum : rowSum rowExp chi110_chunk_023 = 1048 := by decide +kernel
private lemma chi110_chunk_023_residue : rowResidue rowDigit chi110_chunk_023 = 3 := by decide +kernel
private lemma chi110_chunk_024_length : chi110_chunk_024.length = 256 := by decide +kernel
private lemma chi110_chunk_024_sum : rowSum rowExp chi110_chunk_024 = 1048 := by decide +kernel
private lemma chi110_chunk_024_residue : rowResidue rowDigit chi110_chunk_024 = 3 := by decide +kernel
private lemma chi110_chunk_025_length : chi110_chunk_025.length = 256 := by decide +kernel
private lemma chi110_chunk_025_sum : rowSum rowExp chi110_chunk_025 = 1054 := by decide +kernel
private lemma chi110_chunk_025_residue : rowResidue rowDigit chi110_chunk_025 = 7 := by decide +kernel
private lemma chi110_chunk_026_length : chi110_chunk_026.length = 256 := by decide +kernel
private lemma chi110_chunk_026_sum : rowSum rowExp chi110_chunk_026 = 1049 := by decide +kernel
private lemma chi110_chunk_026_residue : rowResidue rowDigit chi110_chunk_026 = 4 := by decide +kernel
private lemma chi110_chunk_027_length : chi110_chunk_027.length = 256 := by decide +kernel
private lemma chi110_chunk_027_sum : rowSum rowExp chi110_chunk_027 = 1051 := by decide +kernel
private lemma chi110_chunk_027_residue : rowResidue rowDigit chi110_chunk_027 = 10 := by decide +kernel
private lemma chi110_chunk_028_length : chi110_chunk_028.length = 256 := by decide +kernel
private lemma chi110_chunk_028_sum : rowSum rowExp chi110_chunk_028 = 1042 := by decide +kernel
private lemma chi110_chunk_028_residue : rowResidue rowDigit chi110_chunk_028 = 8 := by decide +kernel
private lemma chi110_chunk_029_length : chi110_chunk_029.length = 256 := by decide +kernel
private lemma chi110_chunk_029_sum : rowSum rowExp chi110_chunk_029 = 1058 := by decide +kernel
private lemma chi110_chunk_029_residue : rowResidue rowDigit chi110_chunk_029 = 6 := by decide +kernel
private lemma chi110_chunk_030_length : chi110_chunk_030.length = 256 := by decide +kernel
private lemma chi110_chunk_030_sum : rowSum rowExp chi110_chunk_030 = 1052 := by decide +kernel
private lemma chi110_chunk_030_residue : rowResidue rowDigit chi110_chunk_030 = 14 := by decide +kernel
private lemma chi110_chunk_031_length : chi110_chunk_031.length = 256 := by decide +kernel
private lemma chi110_chunk_031_sum : rowSum rowExp chi110_chunk_031 = 1047 := by decide +kernel
private lemma chi110_chunk_031_residue : rowResidue rowDigit chi110_chunk_031 = 12 := by decide +kernel
private lemma chi110_chunk_032_length : chi110_chunk_032.length = 256 := by decide +kernel
private lemma chi110_chunk_032_sum : rowSum rowExp chi110_chunk_032 = 1057 := by decide +kernel
private lemma chi110_chunk_032_residue : rowResidue rowDigit chi110_chunk_032 = 2 := by decide +kernel
private lemma chi110_chunk_033_length : chi110_chunk_033.length = 256 := by decide +kernel
private lemma chi110_chunk_033_sum : rowSum rowExp chi110_chunk_033 = 1064 := by decide +kernel
private lemma chi110_chunk_033_residue : rowResidue rowDigit chi110_chunk_033 = 11 := by decide +kernel
private lemma chi110_chunk_034_length : chi110_chunk_034.length = 256 := by decide +kernel
private lemma chi110_chunk_034_sum : rowSum rowExp chi110_chunk_034 = 1054 := by decide +kernel
private lemma chi110_chunk_034_residue : rowResidue rowDigit chi110_chunk_034 = 8 := by decide +kernel
private lemma chi110_chunk_035_length : chi110_chunk_035.length = 256 := by decide +kernel
private lemma chi110_chunk_035_sum : rowSum rowExp chi110_chunk_035 = 1058 := by decide +kernel
private lemma chi110_chunk_035_residue : rowResidue rowDigit chi110_chunk_035 = 14 := by decide +kernel
private lemma chi110_chunk_036_length : chi110_chunk_036.length = 256 := by decide +kernel
private lemma chi110_chunk_036_sum : rowSum rowExp chi110_chunk_036 = 1062 := by decide +kernel
private lemma chi110_chunk_036_residue : rowResidue rowDigit chi110_chunk_036 = 15 := by decide +kernel
private lemma chi110_chunk_037_length : chi110_chunk_037.length = 256 := by decide +kernel
private lemma chi110_chunk_037_sum : rowSum rowExp chi110_chunk_037 = 1058 := by decide +kernel
private lemma chi110_chunk_037_residue : rowResidue rowDigit chi110_chunk_037 = 6 := by decide +kernel
private lemma chi110_chunk_038_length : chi110_chunk_038.length = 256 := by decide +kernel
private lemma chi110_chunk_038_sum : rowSum rowExp chi110_chunk_038 = 1056 := by decide +kernel
private lemma chi110_chunk_038_residue : rowResidue rowDigit chi110_chunk_038 = 3 := by decide +kernel
private lemma chi110_chunk_039_length : chi110_chunk_039.length = 256 := by decide +kernel
private lemma chi110_chunk_039_sum : rowSum rowExp chi110_chunk_039 = 1045 := by decide +kernel
private lemma chi110_chunk_039_residue : rowResidue rowDigit chi110_chunk_039 = 14 := by decide +kernel
private lemma chi110_chunk_040_length : chi110_chunk_040.length = 256 := by decide +kernel
private lemma chi110_chunk_040_sum : rowSum rowExp chi110_chunk_040 = 1048 := by decide +kernel
private lemma chi110_chunk_040_residue : rowResidue rowDigit chi110_chunk_040 = 16 := by decide +kernel
private lemma chi110_chunk_041_length : chi110_chunk_041.length = 256 := by decide +kernel
private lemma chi110_chunk_041_sum : rowSum rowExp chi110_chunk_041 = 1050 := by decide +kernel
private lemma chi110_chunk_041_residue : rowResidue rowDigit chi110_chunk_041 = 6 := by decide +kernel
private lemma chi110_chunk_042_length : chi110_chunk_042.length = 256 := by decide +kernel
private lemma chi110_chunk_042_sum : rowSum rowExp chi110_chunk_042 = 1047 := by decide +kernel
private lemma chi110_chunk_042_residue : rowResidue rowDigit chi110_chunk_042 = 12 := by decide +kernel
private lemma chi110_chunk_043_length : chi110_chunk_043.length = 256 := by decide +kernel
private lemma chi110_chunk_043_sum : rowSum rowExp chi110_chunk_043 = 1054 := by decide +kernel
private lemma chi110_chunk_043_residue : rowResidue rowDigit chi110_chunk_043 = 8 := by decide +kernel
private lemma chi110_chunk_044_length : chi110_chunk_044.length = 256 := by decide +kernel
private lemma chi110_chunk_044_sum : rowSum rowExp chi110_chunk_044 = 1057 := by decide +kernel
private lemma chi110_chunk_044_residue : rowResidue rowDigit chi110_chunk_044 = 2 := by decide +kernel
private lemma chi110_chunk_045_length : chi110_chunk_045.length = 256 := by decide +kernel
private lemma chi110_chunk_045_sum : rowSum rowExp chi110_chunk_045 = 1051 := by decide +kernel
private lemma chi110_chunk_045_residue : rowResidue rowDigit chi110_chunk_045 = 6 := by decide +kernel
private lemma chi110_chunk_046_length : chi110_chunk_046.length = 256 := by decide +kernel
private lemma chi110_chunk_046_sum : rowSum rowExp chi110_chunk_046 = 1046 := by decide +kernel
private lemma chi110_chunk_046_residue : rowResidue rowDigit chi110_chunk_046 = 7 := by decide +kernel
private lemma chi110_chunk_047_length : chi110_chunk_047.length = 256 := by decide +kernel
private lemma chi110_chunk_047_sum : rowSum rowExp chi110_chunk_047 = 1057 := by decide +kernel
private lemma chi110_chunk_047_residue : rowResidue rowDigit chi110_chunk_047 = 1 := by decide +kernel
private lemma chi110_chunk_048_length : chi110_chunk_048.length = 256 := by decide +kernel
private lemma chi110_chunk_048_sum : rowSum rowExp chi110_chunk_048 = 1055 := by decide +kernel
private lemma chi110_chunk_048_residue : rowResidue rowDigit chi110_chunk_048 = 2 := by decide +kernel
private lemma chi110_chunk_049_length : chi110_chunk_049.length = 256 := by decide +kernel
private lemma chi110_chunk_049_sum : rowSum rowExp chi110_chunk_049 = 1054 := by decide +kernel
private lemma chi110_chunk_049_residue : rowResidue rowDigit chi110_chunk_049 = 13 := by decide +kernel
private lemma chi110_chunk_050_length : chi110_chunk_050.length = 256 := by decide +kernel
private lemma chi110_chunk_050_sum : rowSum rowExp chi110_chunk_050 = 1052 := by decide +kernel
private lemma chi110_chunk_050_residue : rowResidue rowDigit chi110_chunk_050 = 6 := by decide +kernel
private lemma chi110_chunk_051_length : chi110_chunk_051.length = 256 := by decide +kernel
private lemma chi110_chunk_051_sum : rowSum rowExp chi110_chunk_051 = 1056 := by decide +kernel
private lemma chi110_chunk_051_residue : rowResidue rowDigit chi110_chunk_051 = 7 := by decide +kernel
private lemma chi110_chunk_052_length : chi110_chunk_052.length = 256 := by decide +kernel
private lemma chi110_chunk_052_sum : rowSum rowExp chi110_chunk_052 = 1052 := by decide +kernel
private lemma chi110_chunk_052_residue : rowResidue rowDigit chi110_chunk_052 = 8 := by decide +kernel
private lemma chi110_chunk_053_length : chi110_chunk_053.length = 256 := by decide +kernel
private lemma chi110_chunk_053_sum : rowSum rowExp chi110_chunk_053 = 1041 := by decide +kernel
private lemma chi110_chunk_053_residue : rowResidue rowDigit chi110_chunk_053 = 15 := by decide +kernel
private lemma chi110_chunk_054_length : chi110_chunk_054.length = 256 := by decide +kernel
private lemma chi110_chunk_054_sum : rowSum rowExp chi110_chunk_054 = 1059 := by decide +kernel
private lemma chi110_chunk_054_residue : rowResidue rowDigit chi110_chunk_054 = 5 := by decide +kernel
private lemma chi110_chunk_055_length : chi110_chunk_055.length = 256 := by decide +kernel
private lemma chi110_chunk_055_sum : rowSum rowExp chi110_chunk_055 = 1051 := by decide +kernel
private lemma chi110_chunk_055_residue : rowResidue rowDigit chi110_chunk_055 = 9 := by decide +kernel
private lemma chi110_chunk_056_length : chi110_chunk_056.length = 256 := by decide +kernel
private lemma chi110_chunk_056_sum : rowSum rowExp chi110_chunk_056 = 1047 := by decide +kernel
private lemma chi110_chunk_056_residue : rowResidue rowDigit chi110_chunk_056 = 11 := by decide +kernel
private lemma chi110_chunk_057_length : chi110_chunk_057.length = 256 := by decide +kernel
private lemma chi110_chunk_057_sum : rowSum rowExp chi110_chunk_057 = 1043 := by decide +kernel
private lemma chi110_chunk_057_residue : rowResidue rowDigit chi110_chunk_057 = 5 := by decide +kernel
private lemma chi110_chunk_058_length : chi110_chunk_058.length = 256 := by decide +kernel
private lemma chi110_chunk_058_sum : rowSum rowExp chi110_chunk_058 = 1052 := by decide +kernel
private lemma chi110_chunk_058_residue : rowResidue rowDigit chi110_chunk_058 = 6 := by decide +kernel
private lemma chi110_chunk_059_length : chi110_chunk_059.length = 256 := by decide +kernel
private lemma chi110_chunk_059_sum : rowSum rowExp chi110_chunk_059 = 1060 := by decide +kernel
private lemma chi110_chunk_059_residue : rowResidue rowDigit chi110_chunk_059 = 7 := by decide +kernel
private lemma chi110_chunk_060_length : chi110_chunk_060.length = 256 := by decide +kernel
private lemma chi110_chunk_060_sum : rowSum rowExp chi110_chunk_060 = 1058 := by decide +kernel
private lemma chi110_chunk_060_residue : rowResidue rowDigit chi110_chunk_060 = 9 := by decide +kernel
private lemma chi110_chunk_061_length : chi110_chunk_061.length = 256 := by decide +kernel
private lemma chi110_chunk_061_sum : rowSum rowExp chi110_chunk_061 = 1046 := by decide +kernel
private lemma chi110_chunk_061_residue : rowResidue rowDigit chi110_chunk_061 = 1 := by decide +kernel
private lemma chi110_chunk_062_length : chi110_chunk_062.length = 256 := by decide +kernel
private lemma chi110_chunk_062_sum : rowSum rowExp chi110_chunk_062 = 1052 := by decide +kernel
private lemma chi110_chunk_062_residue : rowResidue rowDigit chi110_chunk_062 = 11 := by decide +kernel
private lemma chi110_chunk_063_length : chi110_chunk_063.length = 256 := by decide +kernel
private lemma chi110_chunk_063_sum : rowSum rowExp chi110_chunk_063 = 1049 := by decide +kernel
private lemma chi110_chunk_063_residue : rowResidue rowDigit chi110_chunk_063 = 5 := by decide +kernel
private lemma chi110_chunk_064_length : chi110_chunk_064.length = 256 := by decide +kernel
private lemma chi110_chunk_064_sum : rowSum rowExp chi110_chunk_064 = 1059 := by decide +kernel
private lemma chi110_chunk_064_residue : rowResidue rowDigit chi110_chunk_064 = 16 := by decide +kernel
private lemma chi110_chunk_065_length : chi110_chunk_065.length = 256 := by decide +kernel
private lemma chi110_chunk_065_sum : rowSum rowExp chi110_chunk_065 = 1058 := by decide +kernel
private lemma chi110_chunk_065_residue : rowResidue rowDigit chi110_chunk_065 = 13 := by decide +kernel
private lemma chi110_chunk_066_length : chi110_chunk_066.length = 256 := by decide +kernel
private lemma chi110_chunk_066_sum : rowSum rowExp chi110_chunk_066 = 1054 := by decide +kernel
private lemma chi110_chunk_066_residue : rowResidue rowDigit chi110_chunk_066 = 16 := by decide +kernel
private lemma chi110_chunk_067_length : chi110_chunk_067.length = 256 := by decide +kernel
private lemma chi110_chunk_067_sum : rowSum rowExp chi110_chunk_067 = 1051 := by decide +kernel
private lemma chi110_chunk_067_residue : rowResidue rowDigit chi110_chunk_067 = 5 := by decide +kernel
private lemma chi110_chunk_068_length : chi110_chunk_068.length = 256 := by decide +kernel
private lemma chi110_chunk_068_sum : rowSum rowExp chi110_chunk_068 = 1056 := by decide +kernel
private lemma chi110_chunk_068_residue : rowResidue rowDigit chi110_chunk_068 = 8 := by decide +kernel
private lemma chi110_chunk_069_length : chi110_chunk_069.length = 256 := by decide +kernel
private lemma chi110_chunk_069_sum : rowSum rowExp chi110_chunk_069 = 1051 := by decide +kernel
private lemma chi110_chunk_069_residue : rowResidue rowDigit chi110_chunk_069 = 15 := by decide +kernel
private lemma chi110_chunk_070_length : chi110_chunk_070.length = 256 := by decide +kernel
private lemma chi110_chunk_070_sum : rowSum rowExp chi110_chunk_070 = 1054 := by decide +kernel
private lemma chi110_chunk_070_residue : rowResidue rowDigit chi110_chunk_070 = 2 := by decide +kernel
private lemma chi110_chunk_071_length : chi110_chunk_071.length = 256 := by decide +kernel
private lemma chi110_chunk_071_sum : rowSum rowExp chi110_chunk_071 = 1058 := by decide +kernel
private lemma chi110_chunk_071_residue : rowResidue rowDigit chi110_chunk_071 = 3 := by decide +kernel
private lemma chi110_chunk_072_length : chi110_chunk_072.length = 256 := by decide +kernel
private lemma chi110_chunk_072_sum : rowSum rowExp chi110_chunk_072 = 1053 := by decide +kernel
private lemma chi110_chunk_072_residue : rowResidue rowDigit chi110_chunk_072 = 14 := by decide +kernel
private lemma chi110_chunk_073_length : chi110_chunk_073.length = 256 := by decide +kernel
private lemma chi110_chunk_073_sum : rowSum rowExp chi110_chunk_073 = 1059 := by decide +kernel
private lemma chi110_chunk_073_residue : rowResidue rowDigit chi110_chunk_073 = 11 := by decide +kernel
private lemma chi110_chunk_074_length : chi110_chunk_074.length = 256 := by decide +kernel
private lemma chi110_chunk_074_sum : rowSum rowExp chi110_chunk_074 = 1048 := by decide +kernel
private lemma chi110_chunk_074_residue : rowResidue rowDigit chi110_chunk_074 = 3 := by decide +kernel
private lemma chi110_chunk_075_length : chi110_chunk_075.length = 256 := by decide +kernel
private lemma chi110_chunk_075_sum : rowSum rowExp chi110_chunk_075 = 1060 := by decide +kernel
private lemma chi110_chunk_075_residue : rowResidue rowDigit chi110_chunk_075 = 8 := by decide +kernel
private lemma chi110_chunk_076_length : chi110_chunk_076.length = 256 := by decide +kernel
private lemma chi110_chunk_076_sum : rowSum rowExp chi110_chunk_076 = 1057 := by decide +kernel
private lemma chi110_chunk_076_residue : rowResidue rowDigit chi110_chunk_076 = 8 := by decide +kernel
private lemma chi110_chunk_077_length : chi110_chunk_077.length = 256 := by decide +kernel
private lemma chi110_chunk_077_sum : rowSum rowExp chi110_chunk_077 = 1050 := by decide +kernel
private lemma chi110_chunk_077_residue : rowResidue rowDigit chi110_chunk_077 = 9 := by decide +kernel
private lemma chi110_chunk_078_length : chi110_chunk_078.length = 256 := by decide +kernel
private lemma chi110_chunk_078_sum : rowSum rowExp chi110_chunk_078 = 1057 := by decide +kernel
private lemma chi110_chunk_078_residue : rowResidue rowDigit chi110_chunk_078 = 3 := by decide +kernel
private lemma chi110_chunk_079_length : chi110_chunk_079.length = 256 := by decide +kernel
private lemma chi110_chunk_079_sum : rowSum rowExp chi110_chunk_079 = 1050 := by decide +kernel
private lemma chi110_chunk_079_residue : rowResidue rowDigit chi110_chunk_079 = 15 := by decide +kernel
private lemma chi110_chunk_080_length : chi110_chunk_080.length = 256 := by decide +kernel
private lemma chi110_chunk_080_sum : rowSum rowExp chi110_chunk_080 = 1052 := by decide +kernel
private lemma chi110_chunk_080_residue : rowResidue rowDigit chi110_chunk_080 = 16 := by decide +kernel
private lemma chi110_chunk_081_length : chi110_chunk_081.length = 256 := by decide +kernel
private lemma chi110_chunk_081_sum : rowSum rowExp chi110_chunk_081 = 1058 := by decide +kernel
private lemma chi110_chunk_081_residue : rowResidue rowDigit chi110_chunk_081 = 12 := by decide +kernel
private lemma chi110_chunk_082_length : chi110_chunk_082.length = 256 := by decide +kernel
private lemma chi110_chunk_082_sum : rowSum rowExp chi110_chunk_082 = 1057 := by decide +kernel
private lemma chi110_chunk_082_residue : rowResidue rowDigit chi110_chunk_082 = 2 := by decide +kernel
private lemma chi110_chunk_083_length : chi110_chunk_083.length = 256 := by decide +kernel
private lemma chi110_chunk_083_sum : rowSum rowExp chi110_chunk_083 = 1055 := by decide +kernel
private lemma chi110_chunk_083_residue : rowResidue rowDigit chi110_chunk_083 = 14 := by decide +kernel
private lemma chi110_chunk_084_length : chi110_chunk_084.length = 256 := by decide +kernel
private lemma chi110_chunk_084_sum : rowSum rowExp chi110_chunk_084 = 1055 := by decide +kernel
private lemma chi110_chunk_084_residue : rowResidue rowDigit chi110_chunk_084 = 4 := by decide +kernel
private lemma chi110_chunk_085_length : chi110_chunk_085.length = 256 := by decide +kernel
private lemma chi110_chunk_085_sum : rowSum rowExp chi110_chunk_085 = 1049 := by decide +kernel
private lemma chi110_chunk_085_residue : rowResidue rowDigit chi110_chunk_085 = 10 := by decide +kernel
private lemma chi110_chunk_086_length : chi110_chunk_086.length = 256 := by decide +kernel
private lemma chi110_chunk_086_sum : rowSum rowExp chi110_chunk_086 = 1050 := by decide +kernel
private lemma chi110_chunk_086_residue : rowResidue rowDigit chi110_chunk_086 = 2 := by decide +kernel
private lemma chi110_chunk_087_length : chi110_chunk_087.length = 256 := by decide +kernel
private lemma chi110_chunk_087_sum : rowSum rowExp chi110_chunk_087 = 1049 := by decide +kernel
private lemma chi110_chunk_087_residue : rowResidue rowDigit chi110_chunk_087 = 7 := by decide +kernel
private lemma chi110_chunk_088_length : chi110_chunk_088.length = 256 := by decide +kernel
private lemma chi110_chunk_088_sum : rowSum rowExp chi110_chunk_088 = 1052 := by decide +kernel
private lemma chi110_chunk_088_residue : rowResidue rowDigit chi110_chunk_088 = 9 := by decide +kernel
private lemma chi110_chunk_089_length : chi110_chunk_089.length = 256 := by decide +kernel
private lemma chi110_chunk_089_sum : rowSum rowExp chi110_chunk_089 = 1050 := by decide +kernel
private lemma chi110_chunk_089_residue : rowResidue rowDigit chi110_chunk_089 = 6 := by decide +kernel
private lemma chi110_chunk_090_length : chi110_chunk_090.length = 256 := by decide +kernel
private lemma chi110_chunk_090_sum : rowSum rowExp chi110_chunk_090 = 1056 := by decide +kernel
private lemma chi110_chunk_090_residue : rowResidue rowDigit chi110_chunk_090 = 12 := by decide +kernel
private lemma chi110_chunk_091_length : chi110_chunk_091.length = 256 := by decide +kernel
private lemma chi110_chunk_091_sum : rowSum rowExp chi110_chunk_091 = 1045 := by decide +kernel
private lemma chi110_chunk_091_residue : rowResidue rowDigit chi110_chunk_091 = 11 := by decide +kernel
private lemma chi110_chunk_092_length : chi110_chunk_092.length = 256 := by decide +kernel
private lemma chi110_chunk_092_sum : rowSum rowExp chi110_chunk_092 = 1047 := by decide +kernel
private lemma chi110_chunk_092_residue : rowResidue rowDigit chi110_chunk_092 = 10 := by decide +kernel
private lemma chi110_chunk_093_length : chi110_chunk_093.length = 256 := by decide +kernel
private lemma chi110_chunk_093_sum : rowSum rowExp chi110_chunk_093 = 1053 := by decide +kernel
private lemma chi110_chunk_093_residue : rowResidue rowDigit chi110_chunk_093 = 16 := by decide +kernel
private lemma chi110_chunk_094_length : chi110_chunk_094.length = 256 := by decide +kernel
private lemma chi110_chunk_094_sum : rowSum rowExp chi110_chunk_094 = 1055 := by decide +kernel
private lemma chi110_chunk_094_residue : rowResidue rowDigit chi110_chunk_094 = 11 := by decide +kernel
private lemma chi110_chunk_095_length : chi110_chunk_095.length = 256 := by decide +kernel
private lemma chi110_chunk_095_sum : rowSum rowExp chi110_chunk_095 = 1052 := by decide +kernel
private lemma chi110_chunk_095_residue : rowResidue rowDigit chi110_chunk_095 = 7 := by decide +kernel
private lemma chi110_chunk_096_length : chi110_chunk_096.length = 256 := by decide +kernel
private lemma chi110_chunk_096_sum : rowSum rowExp chi110_chunk_096 = 1049 := by decide +kernel
private lemma chi110_chunk_096_residue : rowResidue rowDigit chi110_chunk_096 = 12 := by decide +kernel
private lemma chi110_chunk_097_length : chi110_chunk_097.length = 256 := by decide +kernel
private lemma chi110_chunk_097_sum : rowSum rowExp chi110_chunk_097 = 1055 := by decide +kernel
private lemma chi110_chunk_097_residue : rowResidue rowDigit chi110_chunk_097 = 4 := by decide +kernel
private lemma chi110_chunk_098_length : chi110_chunk_098.length = 256 := by decide +kernel
private lemma chi110_chunk_098_sum : rowSum rowExp chi110_chunk_098 = 1050 := by decide +kernel
private lemma chi110_chunk_098_residue : rowResidue rowDigit chi110_chunk_098 = 4 := by decide +kernel
private lemma chi110_chunk_099_length : chi110_chunk_099.length = 256 := by decide +kernel
private lemma chi110_chunk_099_sum : rowSum rowExp chi110_chunk_099 = 1058 := by decide +kernel
private lemma chi110_chunk_099_residue : rowResidue rowDigit chi110_chunk_099 = 13 := by decide +kernel
private lemma chi110_chunk_100_length : chi110_chunk_100.length = 256 := by decide +kernel
private lemma chi110_chunk_100_sum : rowSum rowExp chi110_chunk_100 = 1052 := by decide +kernel
private lemma chi110_chunk_100_residue : rowResidue rowDigit chi110_chunk_100 = 4 := by decide +kernel
private lemma chi110_chunk_101_length : chi110_chunk_101.length = 256 := by decide +kernel
private lemma chi110_chunk_101_sum : rowSum rowExp chi110_chunk_101 = 1058 := by decide +kernel
private lemma chi110_chunk_101_residue : rowResidue rowDigit chi110_chunk_101 = 16 := by decide +kernel
private lemma chi110_chunk_102_length : chi110_chunk_102.length = 256 := by decide +kernel
private lemma chi110_chunk_102_sum : rowSum rowExp chi110_chunk_102 = 1057 := by decide +kernel
private lemma chi110_chunk_102_residue : rowResidue rowDigit chi110_chunk_102 = 5 := by decide +kernel
private lemma chi110_chunk_103_length : chi110_chunk_103.length = 256 := by decide +kernel
private lemma chi110_chunk_103_sum : rowSum rowExp chi110_chunk_103 = 1053 := by decide +kernel
private lemma chi110_chunk_103_residue : rowResidue rowDigit chi110_chunk_103 = 11 := by decide +kernel
private lemma chi110_chunk_104_length : chi110_chunk_104.length = 256 := by decide +kernel
private lemma chi110_chunk_104_sum : rowSum rowExp chi110_chunk_104 = 1051 := by decide +kernel
private lemma chi110_chunk_104_residue : rowResidue rowDigit chi110_chunk_104 = 3 := by decide +kernel
private lemma chi110_chunk_105_length : chi110_chunk_105.length = 256 := by decide +kernel
private lemma chi110_chunk_105_sum : rowSum rowExp chi110_chunk_105 = 1056 := by decide +kernel
private lemma chi110_chunk_105_residue : rowResidue rowDigit chi110_chunk_105 = 9 := by decide +kernel
private lemma chi110_chunk_106_length : chi110_chunk_106.length = 256 := by decide +kernel
private lemma chi110_chunk_106_sum : rowSum rowExp chi110_chunk_106 = 1045 := by decide +kernel
private lemma chi110_chunk_106_residue : rowResidue rowDigit chi110_chunk_106 = 11 := by decide +kernel
private lemma chi110_chunk_107_length : chi110_chunk_107.length = 256 := by decide +kernel
private lemma chi110_chunk_107_sum : rowSum rowExp chi110_chunk_107 = 1056 := by decide +kernel
private lemma chi110_chunk_107_residue : rowResidue rowDigit chi110_chunk_107 = 2 := by decide +kernel
private lemma chi110_chunk_108_length : chi110_chunk_108.length = 256 := by decide +kernel
private lemma chi110_chunk_108_sum : rowSum rowExp chi110_chunk_108 = 1050 := by decide +kernel
private lemma chi110_chunk_108_residue : rowResidue rowDigit chi110_chunk_108 = 8 := by decide +kernel
private lemma chi110_chunk_109_length : chi110_chunk_109.length = 256 := by decide +kernel
private lemma chi110_chunk_109_sum : rowSum rowExp chi110_chunk_109 = 1049 := by decide +kernel
private lemma chi110_chunk_109_residue : rowResidue rowDigit chi110_chunk_109 = 3 := by decide +kernel
private lemma chi110_chunk_110_length : chi110_chunk_110.length = 256 := by decide +kernel
private lemma chi110_chunk_110_sum : rowSum rowExp chi110_chunk_110 = 1051 := by decide +kernel
private lemma chi110_chunk_110_residue : rowResidue rowDigit chi110_chunk_110 = 13 := by decide +kernel
private lemma chi110_chunk_111_length : chi110_chunk_111.length = 256 := by decide +kernel
private lemma chi110_chunk_111_sum : rowSum rowExp chi110_chunk_111 = 1051 := by decide +kernel
private lemma chi110_chunk_111_residue : rowResidue rowDigit chi110_chunk_111 = 4 := by decide +kernel
private lemma chi110_chunk_112_length : chi110_chunk_112.length = 256 := by decide +kernel
private lemma chi110_chunk_112_sum : rowSum rowExp chi110_chunk_112 = 1051 := by decide +kernel
private lemma chi110_chunk_112_residue : rowResidue rowDigit chi110_chunk_112 = 9 := by decide +kernel
private lemma chi110_chunk_113_length : chi110_chunk_113.length = 256 := by decide +kernel
private lemma chi110_chunk_113_sum : rowSum rowExp chi110_chunk_113 = 1048 := by decide +kernel
private lemma chi110_chunk_113_residue : rowResidue rowDigit chi110_chunk_113 = 16 := by decide +kernel
private lemma chi110_chunk_114_length : chi110_chunk_114.length = 256 := by decide +kernel
private lemma chi110_chunk_114_sum : rowSum rowExp chi110_chunk_114 = 1050 := by decide +kernel
private lemma chi110_chunk_114_residue : rowResidue rowDigit chi110_chunk_114 = 10 := by decide +kernel
private lemma chi110_chunk_115_length : chi110_chunk_115.length = 256 := by decide +kernel
private lemma chi110_chunk_115_sum : rowSum rowExp chi110_chunk_115 = 1049 := by decide +kernel
private lemma chi110_chunk_115_residue : rowResidue rowDigit chi110_chunk_115 = 7 := by decide +kernel
private lemma chi110_chunk_116_length : chi110_chunk_116.length = 256 := by decide +kernel
private lemma chi110_chunk_116_sum : rowSum rowExp chi110_chunk_116 = 1051 := by decide +kernel
private lemma chi110_chunk_116_residue : rowResidue rowDigit chi110_chunk_116 = 11 := by decide +kernel
private lemma chi110_chunk_117_length : chi110_chunk_117.length = 256 := by decide +kernel
private lemma chi110_chunk_117_sum : rowSum rowExp chi110_chunk_117 = 1062 := by decide +kernel
private lemma chi110_chunk_117_residue : rowResidue rowDigit chi110_chunk_117 = 7 := by decide +kernel
private lemma chi110_chunk_118_length : chi110_chunk_118.length = 256 := by decide +kernel
private lemma chi110_chunk_118_sum : rowSum rowExp chi110_chunk_118 = 1052 := by decide +kernel
private lemma chi110_chunk_118_residue : rowResidue rowDigit chi110_chunk_118 = 11 := by decide +kernel
private lemma chi110_chunk_119_length : chi110_chunk_119.length = 256 := by decide +kernel
private lemma chi110_chunk_119_sum : rowSum rowExp chi110_chunk_119 = 1047 := by decide +kernel
private lemma chi110_chunk_119_residue : rowResidue rowDigit chi110_chunk_119 = 3 := by decide +kernel
private lemma chi110_chunk_120_length : chi110_chunk_120.length = 256 := by decide +kernel
private lemma chi110_chunk_120_sum : rowSum rowExp chi110_chunk_120 = 1051 := by decide +kernel
private lemma chi110_chunk_120_residue : rowResidue rowDigit chi110_chunk_120 = 2 := by decide +kernel
private lemma chi110_chunk_121_length : chi110_chunk_121.length = 256 := by decide +kernel
private lemma chi110_chunk_121_sum : rowSum rowExp chi110_chunk_121 = 1057 := by decide +kernel
private lemma chi110_chunk_121_residue : rowResidue rowDigit chi110_chunk_121 = 3 := by decide +kernel
private lemma chi110_chunk_122_length : chi110_chunk_122.length = 256 := by decide +kernel
private lemma chi110_chunk_122_sum : rowSum rowExp chi110_chunk_122 = 1056 := by decide +kernel
private lemma chi110_chunk_122_residue : rowResidue rowDigit chi110_chunk_122 = 8 := by decide +kernel
private lemma chi110_chunk_123_length : chi110_chunk_123.length = 256 := by decide +kernel
private lemma chi110_chunk_123_sum : rowSum rowExp chi110_chunk_123 = 1056 := by decide +kernel
private lemma chi110_chunk_123_residue : rowResidue rowDigit chi110_chunk_123 = 2 := by decide +kernel
private lemma chi110_chunk_124_length : chi110_chunk_124.length = 256 := by decide +kernel
private lemma chi110_chunk_124_sum : rowSum rowExp chi110_chunk_124 = 1051 := by decide +kernel
private lemma chi110_chunk_124_residue : rowResidue rowDigit chi110_chunk_124 = 14 := by decide +kernel
private lemma chi110_chunk_125_length : chi110_chunk_125.length = 256 := by decide +kernel
private lemma chi110_chunk_125_sum : rowSum rowExp chi110_chunk_125 = 1063 := by decide +kernel
private lemma chi110_chunk_125_residue : rowResidue rowDigit chi110_chunk_125 = 8 := by decide +kernel
private lemma chi110_chunk_126_length : chi110_chunk_126.length = 256 := by decide +kernel
private lemma chi110_chunk_126_sum : rowSum rowExp chi110_chunk_126 = 1053 := by decide +kernel
private lemma chi110_chunk_126_residue : rowResidue rowDigit chi110_chunk_126 = 2 := by decide +kernel
private lemma chi110_chunk_127_length : chi110_chunk_127.length = 256 := by decide +kernel
private lemma chi110_chunk_127_sum : rowSum rowExp chi110_chunk_127 = 1049 := by decide +kernel
private lemma chi110_chunk_127_residue : rowResidue rowDigit chi110_chunk_127 = 8 := by decide +kernel
private lemma chi110_chunk_128_length : chi110_chunk_128.length = 256 := by decide +kernel
private lemma chi110_chunk_128_sum : rowSum rowExp chi110_chunk_128 = 1057 := by decide +kernel
private lemma chi110_chunk_128_residue : rowResidue rowDigit chi110_chunk_128 = 5 := by decide +kernel
private lemma chi110_chunk_129_length : chi110_chunk_129.length = 256 := by decide +kernel
private lemma chi110_chunk_129_sum : rowSum rowExp chi110_chunk_129 = 1056 := by decide +kernel
private lemma chi110_chunk_129_residue : rowResidue rowDigit chi110_chunk_129 = 7 := by decide +kernel
private lemma chi110_chunk_130_length : chi110_chunk_130.length = 256 := by decide +kernel
private lemma chi110_chunk_130_sum : rowSum rowExp chi110_chunk_130 = 1049 := by decide +kernel
private lemma chi110_chunk_130_residue : rowResidue rowDigit chi110_chunk_130 = 7 := by decide +kernel
private lemma chi110_chunk_131_length : chi110_chunk_131.length = 256 := by decide +kernel
private lemma chi110_chunk_131_sum : rowSum rowExp chi110_chunk_131 = 1049 := by decide +kernel
private lemma chi110_chunk_131_residue : rowResidue rowDigit chi110_chunk_131 = 1 := by decide +kernel
private lemma chi110_chunk_132_length : chi110_chunk_132.length = 256 := by decide +kernel
private lemma chi110_chunk_132_sum : rowSum rowExp chi110_chunk_132 = 1048 := by decide +kernel
private lemma chi110_chunk_132_residue : rowResidue rowDigit chi110_chunk_132 = 15 := by decide +kernel
private lemma chi110_chunk_133_length : chi110_chunk_133.length = 256 := by decide +kernel
private lemma chi110_chunk_133_sum : rowSum rowExp chi110_chunk_133 = 1054 := by decide +kernel
private lemma chi110_chunk_133_residue : rowResidue rowDigit chi110_chunk_133 = 14 := by decide +kernel
private lemma chi110_chunk_134_length : chi110_chunk_134.length = 256 := by decide +kernel
private lemma chi110_chunk_134_sum : rowSum rowExp chi110_chunk_134 = 1043 := by decide +kernel
private lemma chi110_chunk_134_residue : rowResidue rowDigit chi110_chunk_134 = 12 := by decide +kernel
private lemma chi110_chunk_135_length : chi110_chunk_135.length = 256 := by decide +kernel
private lemma chi110_chunk_135_sum : rowSum rowExp chi110_chunk_135 = 1055 := by decide +kernel
private lemma chi110_chunk_135_residue : rowResidue rowDigit chi110_chunk_135 = 10 := by decide +kernel
private lemma chi110_chunk_136_length : chi110_chunk_136.length = 256 := by decide +kernel
private lemma chi110_chunk_136_sum : rowSum rowExp chi110_chunk_136 = 1061 := by decide +kernel
private lemma chi110_chunk_136_residue : rowResidue rowDigit chi110_chunk_136 = 7 := by decide +kernel
private lemma chi110_chunk_137_length : chi110_chunk_137.length = 256 := by decide +kernel
private lemma chi110_chunk_137_sum : rowSum rowExp chi110_chunk_137 = 1061 := by decide +kernel
private lemma chi110_chunk_137_residue : rowResidue rowDigit chi110_chunk_137 = 7 := by decide +kernel
private lemma chi110_chunk_138_length : chi110_chunk_138.length = 256 := by decide +kernel
private lemma chi110_chunk_138_sum : rowSum rowExp chi110_chunk_138 = 1048 := by decide +kernel
private lemma chi110_chunk_138_residue : rowResidue rowDigit chi110_chunk_138 = 1 := by decide +kernel
private lemma chi110_chunk_139_length : chi110_chunk_139.length = 256 := by decide +kernel
private lemma chi110_chunk_139_sum : rowSum rowExp chi110_chunk_139 = 1045 := by decide +kernel
private lemma chi110_chunk_139_residue : rowResidue rowDigit chi110_chunk_139 = 4 := by decide +kernel
private lemma chi110_chunk_140_length : chi110_chunk_140.length = 256 := by decide +kernel
private lemma chi110_chunk_140_sum : rowSum rowExp chi110_chunk_140 = 1050 := by decide +kernel
private lemma chi110_chunk_140_residue : rowResidue rowDigit chi110_chunk_140 = 14 := by decide +kernel
private lemma chi110_chunk_141_length : chi110_chunk_141.length = 256 := by decide +kernel
private lemma chi110_chunk_141_sum : rowSum rowExp chi110_chunk_141 = 1056 := by decide +kernel
private lemma chi110_chunk_141_residue : rowResidue rowDigit chi110_chunk_141 = 4 := by decide +kernel
private lemma chi110_chunk_142_length : chi110_chunk_142.length = 256 := by decide +kernel
private lemma chi110_chunk_142_sum : rowSum rowExp chi110_chunk_142 = 1049 := by decide +kernel
private lemma chi110_chunk_142_residue : rowResidue rowDigit chi110_chunk_142 = 10 := by decide +kernel
private lemma chi110_chunk_143_length : chi110_chunk_143.length = 256 := by decide +kernel
private lemma chi110_chunk_143_sum : rowSum rowExp chi110_chunk_143 = 1050 := by decide +kernel
private lemma chi110_chunk_143_residue : rowResidue rowDigit chi110_chunk_143 = 8 := by decide +kernel
private lemma chi110_chunk_144_length : chi110_chunk_144.length = 256 := by decide +kernel
private lemma chi110_chunk_144_sum : rowSum rowExp chi110_chunk_144 = 1049 := by decide +kernel
private lemma chi110_chunk_144_residue : rowResidue rowDigit chi110_chunk_144 = 3 := by decide +kernel
private lemma chi110_chunk_145_length : chi110_chunk_145.length = 256 := by decide +kernel
private lemma chi110_chunk_145_sum : rowSum rowExp chi110_chunk_145 = 1067 := by decide +kernel
private lemma chi110_chunk_145_residue : rowResidue rowDigit chi110_chunk_145 = 11 := by decide +kernel
private lemma chi110_chunk_146_length : chi110_chunk_146.length = 256 := by decide +kernel
private lemma chi110_chunk_146_sum : rowSum rowExp chi110_chunk_146 = 1054 := by decide +kernel
private lemma chi110_chunk_146_residue : rowResidue rowDigit chi110_chunk_146 = 2 := by decide +kernel
private lemma chi110_chunk_147_length : chi110_chunk_147.length = 256 := by decide +kernel
private lemma chi110_chunk_147_sum : rowSum rowExp chi110_chunk_147 = 1064 := by decide +kernel
private lemma chi110_chunk_147_residue : rowResidue rowDigit chi110_chunk_147 = 15 := by decide +kernel
private lemma chi110_chunk_148_length : chi110_chunk_148.length = 256 := by decide +kernel
private lemma chi110_chunk_148_sum : rowSum rowExp chi110_chunk_148 = 1049 := by decide +kernel
private lemma chi110_chunk_148_residue : rowResidue rowDigit chi110_chunk_148 = 7 := by decide +kernel
private lemma chi110_chunk_149_length : chi110_chunk_149.length = 256 := by decide +kernel
private lemma chi110_chunk_149_sum : rowSum rowExp chi110_chunk_149 = 1051 := by decide +kernel
private lemma chi110_chunk_149_residue : rowResidue rowDigit chi110_chunk_149 = 13 := by decide +kernel
private lemma chi110_chunk_150_length : chi110_chunk_150.length = 256 := by decide +kernel
private lemma chi110_chunk_150_sum : rowSum rowExp chi110_chunk_150 = 1050 := by decide +kernel
private lemma chi110_chunk_150_residue : rowResidue rowDigit chi110_chunk_150 = 6 := by decide +kernel
private lemma chi110_chunk_151_length : chi110_chunk_151.length = 256 := by decide +kernel
private lemma chi110_chunk_151_sum : rowSum rowExp chi110_chunk_151 = 1053 := by decide +kernel
private lemma chi110_chunk_151_residue : rowResidue rowDigit chi110_chunk_151 = 6 := by decide +kernel
private lemma chi110_chunk_152_length : chi110_chunk_152.length = 256 := by decide +kernel
private lemma chi110_chunk_152_sum : rowSum rowExp chi110_chunk_152 = 1056 := by decide +kernel
private lemma chi110_chunk_152_residue : rowResidue rowDigit chi110_chunk_152 = 4 := by decide +kernel
private lemma chi110_chunk_153_length : chi110_chunk_153.length = 256 := by decide +kernel
private lemma chi110_chunk_153_sum : rowSum rowExp chi110_chunk_153 = 1062 := by decide +kernel
private lemma chi110_chunk_153_residue : rowResidue rowDigit chi110_chunk_153 = 4 := by decide +kernel
private lemma chi110_chunk_154_length : chi110_chunk_154.length = 256 := by decide +kernel
private lemma chi110_chunk_154_sum : rowSum rowExp chi110_chunk_154 = 1050 := by decide +kernel
private lemma chi110_chunk_154_residue : rowResidue rowDigit chi110_chunk_154 = 6 := by decide +kernel
private lemma chi110_chunk_155_length : chi110_chunk_155.length = 256 := by decide +kernel
private lemma chi110_chunk_155_sum : rowSum rowExp chi110_chunk_155 = 1056 := by decide +kernel
private lemma chi110_chunk_155_residue : rowResidue rowDigit chi110_chunk_155 = 7 := by decide +kernel
private lemma chi110_chunk_156_length : chi110_chunk_156.length = 256 := by decide +kernel
private lemma chi110_chunk_156_sum : rowSum rowExp chi110_chunk_156 = 1046 := by decide +kernel
private lemma chi110_chunk_156_residue : rowResidue rowDigit chi110_chunk_156 = 13 := by decide +kernel
private lemma chi110_chunk_157_length : chi110_chunk_157.length = 100 := by decide +kernel
private lemma chi110_chunk_157_sum : rowSum rowExp chi110_chunk_157 = 410 := by decide +kernel
private lemma chi110_chunk_157_residue : rowResidue rowDigit chi110_chunk_157 = 11 := by decide +kernel

lemma root13_chi110_length : chi110_data.length = 2 * 20146 := by
  rw [chi110_data, rowLength_flatten]
  simp only [chi110_chunks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    chi110_chunk_000_length,
    chi110_chunk_001_length,
    chi110_chunk_002_length,
    chi110_chunk_003_length,
    chi110_chunk_004_length,
    chi110_chunk_005_length,
    chi110_chunk_006_length,
    chi110_chunk_007_length,
    chi110_chunk_008_length,
    chi110_chunk_009_length,
    chi110_chunk_010_length,
    chi110_chunk_011_length,
    chi110_chunk_012_length,
    chi110_chunk_013_length,
    chi110_chunk_014_length,
    chi110_chunk_015_length,
    chi110_chunk_016_length,
    chi110_chunk_017_length,
    chi110_chunk_018_length,
    chi110_chunk_019_length,
    chi110_chunk_020_length,
    chi110_chunk_021_length,
    chi110_chunk_022_length,
    chi110_chunk_023_length,
    chi110_chunk_024_length,
    chi110_chunk_025_length,
    chi110_chunk_026_length,
    chi110_chunk_027_length,
    chi110_chunk_028_length,
    chi110_chunk_029_length,
    chi110_chunk_030_length,
    chi110_chunk_031_length,
    chi110_chunk_032_length,
    chi110_chunk_033_length,
    chi110_chunk_034_length,
    chi110_chunk_035_length,
    chi110_chunk_036_length,
    chi110_chunk_037_length,
    chi110_chunk_038_length,
    chi110_chunk_039_length,
    chi110_chunk_040_length,
    chi110_chunk_041_length,
    chi110_chunk_042_length,
    chi110_chunk_043_length,
    chi110_chunk_044_length,
    chi110_chunk_045_length,
    chi110_chunk_046_length,
    chi110_chunk_047_length,
    chi110_chunk_048_length,
    chi110_chunk_049_length,
    chi110_chunk_050_length,
    chi110_chunk_051_length,
    chi110_chunk_052_length,
    chi110_chunk_053_length,
    chi110_chunk_054_length,
    chi110_chunk_055_length,
    chi110_chunk_056_length,
    chi110_chunk_057_length,
    chi110_chunk_058_length,
    chi110_chunk_059_length,
    chi110_chunk_060_length,
    chi110_chunk_061_length,
    chi110_chunk_062_length,
    chi110_chunk_063_length,
    chi110_chunk_064_length,
    chi110_chunk_065_length,
    chi110_chunk_066_length,
    chi110_chunk_067_length,
    chi110_chunk_068_length,
    chi110_chunk_069_length,
    chi110_chunk_070_length,
    chi110_chunk_071_length,
    chi110_chunk_072_length,
    chi110_chunk_073_length,
    chi110_chunk_074_length,
    chi110_chunk_075_length,
    chi110_chunk_076_length,
    chi110_chunk_077_length,
    chi110_chunk_078_length,
    chi110_chunk_079_length,
    chi110_chunk_080_length,
    chi110_chunk_081_length,
    chi110_chunk_082_length,
    chi110_chunk_083_length,
    chi110_chunk_084_length,
    chi110_chunk_085_length,
    chi110_chunk_086_length,
    chi110_chunk_087_length,
    chi110_chunk_088_length,
    chi110_chunk_089_length,
    chi110_chunk_090_length,
    chi110_chunk_091_length,
    chi110_chunk_092_length,
    chi110_chunk_093_length,
    chi110_chunk_094_length,
    chi110_chunk_095_length,
    chi110_chunk_096_length,
    chi110_chunk_097_length,
    chi110_chunk_098_length,
    chi110_chunk_099_length,
    chi110_chunk_100_length,
    chi110_chunk_101_length,
    chi110_chunk_102_length,
    chi110_chunk_103_length,
    chi110_chunk_104_length,
    chi110_chunk_105_length,
    chi110_chunk_106_length,
    chi110_chunk_107_length,
    chi110_chunk_108_length,
    chi110_chunk_109_length,
    chi110_chunk_110_length,
    chi110_chunk_111_length,
    chi110_chunk_112_length,
    chi110_chunk_113_length,
    chi110_chunk_114_length,
    chi110_chunk_115_length,
    chi110_chunk_116_length,
    chi110_chunk_117_length,
    chi110_chunk_118_length,
    chi110_chunk_119_length,
    chi110_chunk_120_length,
    chi110_chunk_121_length,
    chi110_chunk_122_length,
    chi110_chunk_123_length,
    chi110_chunk_124_length,
    chi110_chunk_125_length,
    chi110_chunk_126_length,
    chi110_chunk_127_length,
    chi110_chunk_128_length,
    chi110_chunk_129_length,
    chi110_chunk_130_length,
    chi110_chunk_131_length,
    chi110_chunk_132_length,
    chi110_chunk_133_length,
    chi110_chunk_134_length,
    chi110_chunk_135_length,
    chi110_chunk_136_length,
    chi110_chunk_137_length,
    chi110_chunk_138_length,
    chi110_chunk_139_length,
    chi110_chunk_140_length,
    chi110_chunk_141_length,
    chi110_chunk_142_length,
    chi110_chunk_143_length,
    chi110_chunk_144_length,
    chi110_chunk_145_length,
    chi110_chunk_146_length,
    chi110_chunk_147_length,
    chi110_chunk_148_length,
    chi110_chunk_149_length,
    chi110_chunk_150_length,
    chi110_chunk_151_length,
    chi110_chunk_152_length,
    chi110_chunk_153_length,
    chi110_chunk_154_length,
    chi110_chunk_155_length,
    chi110_chunk_156_length,
    chi110_chunk_157_length]
  decide +kernel

lemma root13_chi110_sum : rowSum rowExp chi110_data = 2 * 82842 := by
  rw [chi110_data, rowSum_flatten]
  simp only [chi110_chunks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    chi110_chunk_000_sum,
    chi110_chunk_001_sum,
    chi110_chunk_002_sum,
    chi110_chunk_003_sum,
    chi110_chunk_004_sum,
    chi110_chunk_005_sum,
    chi110_chunk_006_sum,
    chi110_chunk_007_sum,
    chi110_chunk_008_sum,
    chi110_chunk_009_sum,
    chi110_chunk_010_sum,
    chi110_chunk_011_sum,
    chi110_chunk_012_sum,
    chi110_chunk_013_sum,
    chi110_chunk_014_sum,
    chi110_chunk_015_sum,
    chi110_chunk_016_sum,
    chi110_chunk_017_sum,
    chi110_chunk_018_sum,
    chi110_chunk_019_sum,
    chi110_chunk_020_sum,
    chi110_chunk_021_sum,
    chi110_chunk_022_sum,
    chi110_chunk_023_sum,
    chi110_chunk_024_sum,
    chi110_chunk_025_sum,
    chi110_chunk_026_sum,
    chi110_chunk_027_sum,
    chi110_chunk_028_sum,
    chi110_chunk_029_sum,
    chi110_chunk_030_sum,
    chi110_chunk_031_sum,
    chi110_chunk_032_sum,
    chi110_chunk_033_sum,
    chi110_chunk_034_sum,
    chi110_chunk_035_sum,
    chi110_chunk_036_sum,
    chi110_chunk_037_sum,
    chi110_chunk_038_sum,
    chi110_chunk_039_sum,
    chi110_chunk_040_sum,
    chi110_chunk_041_sum,
    chi110_chunk_042_sum,
    chi110_chunk_043_sum,
    chi110_chunk_044_sum,
    chi110_chunk_045_sum,
    chi110_chunk_046_sum,
    chi110_chunk_047_sum,
    chi110_chunk_048_sum,
    chi110_chunk_049_sum,
    chi110_chunk_050_sum,
    chi110_chunk_051_sum,
    chi110_chunk_052_sum,
    chi110_chunk_053_sum,
    chi110_chunk_054_sum,
    chi110_chunk_055_sum,
    chi110_chunk_056_sum,
    chi110_chunk_057_sum,
    chi110_chunk_058_sum,
    chi110_chunk_059_sum,
    chi110_chunk_060_sum,
    chi110_chunk_061_sum,
    chi110_chunk_062_sum,
    chi110_chunk_063_sum,
    chi110_chunk_064_sum,
    chi110_chunk_065_sum,
    chi110_chunk_066_sum,
    chi110_chunk_067_sum,
    chi110_chunk_068_sum,
    chi110_chunk_069_sum,
    chi110_chunk_070_sum,
    chi110_chunk_071_sum,
    chi110_chunk_072_sum,
    chi110_chunk_073_sum,
    chi110_chunk_074_sum,
    chi110_chunk_075_sum,
    chi110_chunk_076_sum,
    chi110_chunk_077_sum,
    chi110_chunk_078_sum,
    chi110_chunk_079_sum,
    chi110_chunk_080_sum,
    chi110_chunk_081_sum,
    chi110_chunk_082_sum,
    chi110_chunk_083_sum,
    chi110_chunk_084_sum,
    chi110_chunk_085_sum,
    chi110_chunk_086_sum,
    chi110_chunk_087_sum,
    chi110_chunk_088_sum,
    chi110_chunk_089_sum,
    chi110_chunk_090_sum,
    chi110_chunk_091_sum,
    chi110_chunk_092_sum,
    chi110_chunk_093_sum,
    chi110_chunk_094_sum,
    chi110_chunk_095_sum,
    chi110_chunk_096_sum,
    chi110_chunk_097_sum,
    chi110_chunk_098_sum,
    chi110_chunk_099_sum,
    chi110_chunk_100_sum,
    chi110_chunk_101_sum,
    chi110_chunk_102_sum,
    chi110_chunk_103_sum,
    chi110_chunk_104_sum,
    chi110_chunk_105_sum,
    chi110_chunk_106_sum,
    chi110_chunk_107_sum,
    chi110_chunk_108_sum,
    chi110_chunk_109_sum,
    chi110_chunk_110_sum,
    chi110_chunk_111_sum,
    chi110_chunk_112_sum,
    chi110_chunk_113_sum,
    chi110_chunk_114_sum,
    chi110_chunk_115_sum,
    chi110_chunk_116_sum,
    chi110_chunk_117_sum,
    chi110_chunk_118_sum,
    chi110_chunk_119_sum,
    chi110_chunk_120_sum,
    chi110_chunk_121_sum,
    chi110_chunk_122_sum,
    chi110_chunk_123_sum,
    chi110_chunk_124_sum,
    chi110_chunk_125_sum,
    chi110_chunk_126_sum,
    chi110_chunk_127_sum,
    chi110_chunk_128_sum,
    chi110_chunk_129_sum,
    chi110_chunk_130_sum,
    chi110_chunk_131_sum,
    chi110_chunk_132_sum,
    chi110_chunk_133_sum,
    chi110_chunk_134_sum,
    chi110_chunk_135_sum,
    chi110_chunk_136_sum,
    chi110_chunk_137_sum,
    chi110_chunk_138_sum,
    chi110_chunk_139_sum,
    chi110_chunk_140_sum,
    chi110_chunk_141_sum,
    chi110_chunk_142_sum,
    chi110_chunk_143_sum,
    chi110_chunk_144_sum,
    chi110_chunk_145_sum,
    chi110_chunk_146_sum,
    chi110_chunk_147_sum,
    chi110_chunk_148_sum,
    chi110_chunk_149_sum,
    chi110_chunk_150_sum,
    chi110_chunk_151_sum,
    chi110_chunk_152_sum,
    chi110_chunk_153_sum,
    chi110_chunk_154_sum,
    chi110_chunk_155_sum,
    chi110_chunk_156_sum,
    chi110_chunk_157_sum]
  decide +kernel

lemma root13_chi110_residue : rowResidue rowDigit chi110_data = ((3 * 3 : ℤ) : ZMod 17) := by
  rw [chi110_data, rowResidue_flatten]
  simp only [chi110_chunks, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    chi110_chunk_000_residue,
    chi110_chunk_001_residue,
    chi110_chunk_002_residue,
    chi110_chunk_003_residue,
    chi110_chunk_004_residue,
    chi110_chunk_005_residue,
    chi110_chunk_006_residue,
    chi110_chunk_007_residue,
    chi110_chunk_008_residue,
    chi110_chunk_009_residue,
    chi110_chunk_010_residue,
    chi110_chunk_011_residue,
    chi110_chunk_012_residue,
    chi110_chunk_013_residue,
    chi110_chunk_014_residue,
    chi110_chunk_015_residue,
    chi110_chunk_016_residue,
    chi110_chunk_017_residue,
    chi110_chunk_018_residue,
    chi110_chunk_019_residue,
    chi110_chunk_020_residue,
    chi110_chunk_021_residue,
    chi110_chunk_022_residue,
    chi110_chunk_023_residue,
    chi110_chunk_024_residue,
    chi110_chunk_025_residue,
    chi110_chunk_026_residue,
    chi110_chunk_027_residue,
    chi110_chunk_028_residue,
    chi110_chunk_029_residue,
    chi110_chunk_030_residue,
    chi110_chunk_031_residue,
    chi110_chunk_032_residue,
    chi110_chunk_033_residue,
    chi110_chunk_034_residue,
    chi110_chunk_035_residue,
    chi110_chunk_036_residue,
    chi110_chunk_037_residue,
    chi110_chunk_038_residue,
    chi110_chunk_039_residue,
    chi110_chunk_040_residue,
    chi110_chunk_041_residue,
    chi110_chunk_042_residue,
    chi110_chunk_043_residue,
    chi110_chunk_044_residue,
    chi110_chunk_045_residue,
    chi110_chunk_046_residue,
    chi110_chunk_047_residue,
    chi110_chunk_048_residue,
    chi110_chunk_049_residue,
    chi110_chunk_050_residue,
    chi110_chunk_051_residue,
    chi110_chunk_052_residue,
    chi110_chunk_053_residue,
    chi110_chunk_054_residue,
    chi110_chunk_055_residue,
    chi110_chunk_056_residue,
    chi110_chunk_057_residue,
    chi110_chunk_058_residue,
    chi110_chunk_059_residue,
    chi110_chunk_060_residue,
    chi110_chunk_061_residue,
    chi110_chunk_062_residue,
    chi110_chunk_063_residue,
    chi110_chunk_064_residue,
    chi110_chunk_065_residue,
    chi110_chunk_066_residue,
    chi110_chunk_067_residue,
    chi110_chunk_068_residue,
    chi110_chunk_069_residue,
    chi110_chunk_070_residue,
    chi110_chunk_071_residue,
    chi110_chunk_072_residue,
    chi110_chunk_073_residue,
    chi110_chunk_074_residue,
    chi110_chunk_075_residue,
    chi110_chunk_076_residue,
    chi110_chunk_077_residue,
    chi110_chunk_078_residue,
    chi110_chunk_079_residue,
    chi110_chunk_080_residue,
    chi110_chunk_081_residue,
    chi110_chunk_082_residue,
    chi110_chunk_083_residue,
    chi110_chunk_084_residue,
    chi110_chunk_085_residue,
    chi110_chunk_086_residue,
    chi110_chunk_087_residue,
    chi110_chunk_088_residue,
    chi110_chunk_089_residue,
    chi110_chunk_090_residue,
    chi110_chunk_091_residue,
    chi110_chunk_092_residue,
    chi110_chunk_093_residue,
    chi110_chunk_094_residue,
    chi110_chunk_095_residue,
    chi110_chunk_096_residue,
    chi110_chunk_097_residue,
    chi110_chunk_098_residue,
    chi110_chunk_099_residue,
    chi110_chunk_100_residue,
    chi110_chunk_101_residue,
    chi110_chunk_102_residue,
    chi110_chunk_103_residue,
    chi110_chunk_104_residue,
    chi110_chunk_105_residue,
    chi110_chunk_106_residue,
    chi110_chunk_107_residue,
    chi110_chunk_108_residue,
    chi110_chunk_109_residue,
    chi110_chunk_110_residue,
    chi110_chunk_111_residue,
    chi110_chunk_112_residue,
    chi110_chunk_113_residue,
    chi110_chunk_114_residue,
    chi110_chunk_115_residue,
    chi110_chunk_116_residue,
    chi110_chunk_117_residue,
    chi110_chunk_118_residue,
    chi110_chunk_119_residue,
    chi110_chunk_120_residue,
    chi110_chunk_121_residue,
    chi110_chunk_122_residue,
    chi110_chunk_123_residue,
    chi110_chunk_124_residue,
    chi110_chunk_125_residue,
    chi110_chunk_126_residue,
    chi110_chunk_127_residue,
    chi110_chunk_128_residue,
    chi110_chunk_129_residue,
    chi110_chunk_130_residue,
    chi110_chunk_131_residue,
    chi110_chunk_132_residue,
    chi110_chunk_133_residue,
    chi110_chunk_134_residue,
    chi110_chunk_135_residue,
    chi110_chunk_136_residue,
    chi110_chunk_137_residue,
    chi110_chunk_138_residue,
    chi110_chunk_139_residue,
    chi110_chunk_140_residue,
    chi110_chunk_141_residue,
    chi110_chunk_142_residue,
    chi110_chunk_143_residue,
    chi110_chunk_144_residue,
    chi110_chunk_145_residue,
    chi110_chunk_146_residue,
    chi110_chunk_147_residue,
    chi110_chunk_148_residue,
    chi110_chunk_149_residue,
    chi110_chunk_150_residue,
    chi110_chunk_151_residue,
    chi110_chunk_152_residue,
    chi110_chunk_153_residue,
    chi110_chunk_154_residue,
    chi110_chunk_155_residue,
    chi110_chunk_156_residue,
    chi110_chunk_157_residue]
  decide +kernel

theorem root13_chi110_isSquare_at_w :
    IsSquare (algebraMap K28Cubic.K (New.LocField w)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K chi110_integral)) := by
  change IsSquare (loc w (integralProduct chi110_data))
  exact integralProduct_square w pi pi_mem pi_ne_zero pi_val two_not_mem seventeen_mem
    rowExp rowDigit chi110_data 82842 20146 3 6
    (fun x _ => row_congr x) root13_chi110_sum root13_chi110_length
    (by decide) root13_chi110_residue

#print axioms root13_chi110_isSquare_at_w
end SeventeenCertificate.Sol.Root13
