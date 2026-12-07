import P17SolRoot13

open NumberField
open Elkies28.K28KummerWitnessData
namespace SeventeenCertificate.Sol.Root13
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/- Evaluate only original source chunks, never a generator-provided copy of the rows. -/
private lemma chi101_chunk_000_length : chi101_chunk_000.length = 256 := by decide +kernel
private lemma chi101_chunk_000_sum : rowSum rowExp chi101_chunk_000 = 1056 := by decide +kernel
private lemma chi101_chunk_000_residue : rowResidue rowDigit chi101_chunk_000 = 15 := by decide +kernel
private lemma chi101_chunk_001_length : chi101_chunk_001.length = 256 := by decide +kernel
private lemma chi101_chunk_001_sum : rowSum rowExp chi101_chunk_001 = 1055 := by decide +kernel
private lemma chi101_chunk_001_residue : rowResidue rowDigit chi101_chunk_001 = 1 := by decide +kernel
private lemma chi101_chunk_002_length : chi101_chunk_002.length = 256 := by decide +kernel
private lemma chi101_chunk_002_sum : rowSum rowExp chi101_chunk_002 = 1062 := by decide +kernel
private lemma chi101_chunk_002_residue : rowResidue rowDigit chi101_chunk_002 = 5 := by decide +kernel
private lemma chi101_chunk_003_length : chi101_chunk_003.length = 256 := by decide +kernel
private lemma chi101_chunk_003_sum : rowSum rowExp chi101_chunk_003 = 1055 := by decide +kernel
private lemma chi101_chunk_003_residue : rowResidue rowDigit chi101_chunk_003 = 1 := by decide +kernel
private lemma chi101_chunk_004_length : chi101_chunk_004.length = 256 := by decide +kernel
private lemma chi101_chunk_004_sum : rowSum rowExp chi101_chunk_004 = 1057 := by decide +kernel
private lemma chi101_chunk_004_residue : rowResidue rowDigit chi101_chunk_004 = 16 := by decide +kernel
private lemma chi101_chunk_005_length : chi101_chunk_005.length = 256 := by decide +kernel
private lemma chi101_chunk_005_sum : rowSum rowExp chi101_chunk_005 = 1051 := by decide +kernel
private lemma chi101_chunk_005_residue : rowResidue rowDigit chi101_chunk_005 = 1 := by decide +kernel
private lemma chi101_chunk_006_length : chi101_chunk_006.length = 256 := by decide +kernel
private lemma chi101_chunk_006_sum : rowSum rowExp chi101_chunk_006 = 1043 := by decide +kernel
private lemma chi101_chunk_006_residue : rowResidue rowDigit chi101_chunk_006 = 8 := by decide +kernel
private lemma chi101_chunk_007_length : chi101_chunk_007.length = 256 := by decide +kernel
private lemma chi101_chunk_007_sum : rowSum rowExp chi101_chunk_007 = 1057 := by decide +kernel
private lemma chi101_chunk_007_residue : rowResidue rowDigit chi101_chunk_007 = 3 := by decide +kernel
private lemma chi101_chunk_008_length : chi101_chunk_008.length = 256 := by decide +kernel
private lemma chi101_chunk_008_sum : rowSum rowExp chi101_chunk_008 = 1068 := by decide +kernel
private lemma chi101_chunk_008_residue : rowResidue rowDigit chi101_chunk_008 = 16 := by decide +kernel
private lemma chi101_chunk_009_length : chi101_chunk_009.length = 256 := by decide +kernel
private lemma chi101_chunk_009_sum : rowSum rowExp chi101_chunk_009 = 1053 := by decide +kernel
private lemma chi101_chunk_009_residue : rowResidue rowDigit chi101_chunk_009 = 3 := by decide +kernel
private lemma chi101_chunk_010_length : chi101_chunk_010.length = 256 := by decide +kernel
private lemma chi101_chunk_010_sum : rowSum rowExp chi101_chunk_010 = 1055 := by decide +kernel
private lemma chi101_chunk_010_residue : rowResidue rowDigit chi101_chunk_010 = 15 := by decide +kernel
private lemma chi101_chunk_011_length : chi101_chunk_011.length = 256 := by decide +kernel
private lemma chi101_chunk_011_sum : rowSum rowExp chi101_chunk_011 = 1050 := by decide +kernel
private lemma chi101_chunk_011_residue : rowResidue rowDigit chi101_chunk_011 = 15 := by decide +kernel
private lemma chi101_chunk_012_length : chi101_chunk_012.length = 256 := by decide +kernel
private lemma chi101_chunk_012_sum : rowSum rowExp chi101_chunk_012 = 1047 := by decide +kernel
private lemma chi101_chunk_012_residue : rowResidue rowDigit chi101_chunk_012 = 2 := by decide +kernel
private lemma chi101_chunk_013_length : chi101_chunk_013.length = 256 := by decide +kernel
private lemma chi101_chunk_013_sum : rowSum rowExp chi101_chunk_013 = 1052 := by decide +kernel
private lemma chi101_chunk_013_residue : rowResidue rowDigit chi101_chunk_013 = 11 := by decide +kernel
private lemma chi101_chunk_014_length : chi101_chunk_014.length = 256 := by decide +kernel
private lemma chi101_chunk_014_sum : rowSum rowExp chi101_chunk_014 = 1061 := by decide +kernel
private lemma chi101_chunk_014_residue : rowResidue rowDigit chi101_chunk_014 = 2 := by decide +kernel
private lemma chi101_chunk_015_length : chi101_chunk_015.length = 256 := by decide +kernel
private lemma chi101_chunk_015_sum : rowSum rowExp chi101_chunk_015 = 1051 := by decide +kernel
private lemma chi101_chunk_015_residue : rowResidue rowDigit chi101_chunk_015 = 5 := by decide +kernel
private lemma chi101_chunk_016_length : chi101_chunk_016.length = 256 := by decide +kernel
private lemma chi101_chunk_016_sum : rowSum rowExp chi101_chunk_016 = 1043 := by decide +kernel
private lemma chi101_chunk_016_residue : rowResidue rowDigit chi101_chunk_016 = 9 := by decide +kernel
private lemma chi101_chunk_017_length : chi101_chunk_017.length = 256 := by decide +kernel
private lemma chi101_chunk_017_sum : rowSum rowExp chi101_chunk_017 = 1050 := by decide +kernel
private lemma chi101_chunk_017_residue : rowResidue rowDigit chi101_chunk_017 = 14 := by decide +kernel
private lemma chi101_chunk_018_length : chi101_chunk_018.length = 256 := by decide +kernel
private lemma chi101_chunk_018_sum : rowSum rowExp chi101_chunk_018 = 1052 := by decide +kernel
private lemma chi101_chunk_018_residue : rowResidue rowDigit chi101_chunk_018 = 10 := by decide +kernel
private lemma chi101_chunk_019_length : chi101_chunk_019.length = 256 := by decide +kernel
private lemma chi101_chunk_019_sum : rowSum rowExp chi101_chunk_019 = 1053 := by decide +kernel
private lemma chi101_chunk_019_residue : rowResidue rowDigit chi101_chunk_019 = 11 := by decide +kernel
private lemma chi101_chunk_020_length : chi101_chunk_020.length = 256 := by decide +kernel
private lemma chi101_chunk_020_sum : rowSum rowExp chi101_chunk_020 = 1055 := by decide +kernel
private lemma chi101_chunk_020_residue : rowResidue rowDigit chi101_chunk_020 = 2 := by decide +kernel
private lemma chi101_chunk_021_length : chi101_chunk_021.length = 256 := by decide +kernel
private lemma chi101_chunk_021_sum : rowSum rowExp chi101_chunk_021 = 1055 := by decide +kernel
private lemma chi101_chunk_021_residue : rowResidue rowDigit chi101_chunk_021 = 9 := by decide +kernel
private lemma chi101_chunk_022_length : chi101_chunk_022.length = 256 := by decide +kernel
private lemma chi101_chunk_022_sum : rowSum rowExp chi101_chunk_022 = 1043 := by decide +kernel
private lemma chi101_chunk_022_residue : rowResidue rowDigit chi101_chunk_022 = 15 := by decide +kernel
private lemma chi101_chunk_023_length : chi101_chunk_023.length = 256 := by decide +kernel
private lemma chi101_chunk_023_sum : rowSum rowExp chi101_chunk_023 = 1049 := by decide +kernel
private lemma chi101_chunk_023_residue : rowResidue rowDigit chi101_chunk_023 = 16 := by decide +kernel
private lemma chi101_chunk_024_length : chi101_chunk_024.length = 256 := by decide +kernel
private lemma chi101_chunk_024_sum : rowSum rowExp chi101_chunk_024 = 1048 := by decide +kernel
private lemma chi101_chunk_024_residue : rowResidue rowDigit chi101_chunk_024 = 1 := by decide +kernel
private lemma chi101_chunk_025_length : chi101_chunk_025.length = 256 := by decide +kernel
private lemma chi101_chunk_025_sum : rowSum rowExp chi101_chunk_025 = 1052 := by decide +kernel
private lemma chi101_chunk_025_residue : rowResidue rowDigit chi101_chunk_025 = 8 := by decide +kernel
private lemma chi101_chunk_026_length : chi101_chunk_026.length = 256 := by decide +kernel
private lemma chi101_chunk_026_sum : rowSum rowExp chi101_chunk_026 = 1056 := by decide +kernel
private lemma chi101_chunk_026_residue : rowResidue rowDigit chi101_chunk_026 = 2 := by decide +kernel
private lemma chi101_chunk_027_length : chi101_chunk_027.length = 256 := by decide +kernel
private lemma chi101_chunk_027_sum : rowSum rowExp chi101_chunk_027 = 1042 := by decide +kernel
private lemma chi101_chunk_027_residue : rowResidue rowDigit chi101_chunk_027 = 13 := by decide +kernel
private lemma chi101_chunk_028_length : chi101_chunk_028.length = 256 := by decide +kernel
private lemma chi101_chunk_028_sum : rowSum rowExp chi101_chunk_028 = 1043 := by decide +kernel
private lemma chi101_chunk_028_residue : rowResidue rowDigit chi101_chunk_028 = 2 := by decide +kernel
private lemma chi101_chunk_029_length : chi101_chunk_029.length = 256 := by decide +kernel
private lemma chi101_chunk_029_sum : rowSum rowExp chi101_chunk_029 = 1055 := by decide +kernel
private lemma chi101_chunk_029_residue : rowResidue rowDigit chi101_chunk_029 = 15 := by decide +kernel
private lemma chi101_chunk_030_length : chi101_chunk_030.length = 256 := by decide +kernel
private lemma chi101_chunk_030_sum : rowSum rowExp chi101_chunk_030 = 1048 := by decide +kernel
private lemma chi101_chunk_030_residue : rowResidue rowDigit chi101_chunk_030 = 10 := by decide +kernel
private lemma chi101_chunk_031_length : chi101_chunk_031.length = 256 := by decide +kernel
private lemma chi101_chunk_031_sum : rowSum rowExp chi101_chunk_031 = 1048 := by decide +kernel
private lemma chi101_chunk_031_residue : rowResidue rowDigit chi101_chunk_031 = 13 := by decide +kernel
private lemma chi101_chunk_032_length : chi101_chunk_032.length = 256 := by decide +kernel
private lemma chi101_chunk_032_sum : rowSum rowExp chi101_chunk_032 = 1058 := by decide +kernel
private lemma chi101_chunk_032_residue : rowResidue rowDigit chi101_chunk_032 = 4 := by decide +kernel
private lemma chi101_chunk_033_length : chi101_chunk_033.length = 256 := by decide +kernel
private lemma chi101_chunk_033_sum : rowSum rowExp chi101_chunk_033 = 1056 := by decide +kernel
private lemma chi101_chunk_033_residue : rowResidue rowDigit chi101_chunk_033 = 7 := by decide +kernel
private lemma chi101_chunk_034_length : chi101_chunk_034.length = 256 := by decide +kernel
private lemma chi101_chunk_034_sum : rowSum rowExp chi101_chunk_034 = 1054 := by decide +kernel
private lemma chi101_chunk_034_residue : rowResidue rowDigit chi101_chunk_034 = 10 := by decide +kernel
private lemma chi101_chunk_035_length : chi101_chunk_035.length = 256 := by decide +kernel
private lemma chi101_chunk_035_sum : rowSum rowExp chi101_chunk_035 = 1053 := by decide +kernel
private lemma chi101_chunk_035_residue : rowResidue rowDigit chi101_chunk_035 = 3 := by decide +kernel
private lemma chi101_chunk_036_length : chi101_chunk_036.length = 256 := by decide +kernel
private lemma chi101_chunk_036_sum : rowSum rowExp chi101_chunk_036 = 1057 := by decide +kernel
private lemma chi101_chunk_036_residue : rowResidue rowDigit chi101_chunk_036 = 3 := by decide +kernel
private lemma chi101_chunk_037_length : chi101_chunk_037.length = 256 := by decide +kernel
private lemma chi101_chunk_037_sum : rowSum rowExp chi101_chunk_037 = 1054 := by decide +kernel
private lemma chi101_chunk_037_residue : rowResidue rowDigit chi101_chunk_037 = 3 := by decide +kernel
private lemma chi101_chunk_038_length : chi101_chunk_038.length = 256 := by decide +kernel
private lemma chi101_chunk_038_sum : rowSum rowExp chi101_chunk_038 = 1058 := by decide +kernel
private lemma chi101_chunk_038_residue : rowResidue rowDigit chi101_chunk_038 = 1 := by decide +kernel
private lemma chi101_chunk_039_length : chi101_chunk_039.length = 256 := by decide +kernel
private lemma chi101_chunk_039_sum : rowSum rowExp chi101_chunk_039 = 1045 := by decide +kernel
private lemma chi101_chunk_039_residue : rowResidue rowDigit chi101_chunk_039 = 6 := by decide +kernel
private lemma chi101_chunk_040_length : chi101_chunk_040.length = 256 := by decide +kernel
private lemma chi101_chunk_040_sum : rowSum rowExp chi101_chunk_040 = 1055 := by decide +kernel
private lemma chi101_chunk_040_residue : rowResidue rowDigit chi101_chunk_040 = 6 := by decide +kernel
private lemma chi101_chunk_041_length : chi101_chunk_041.length = 256 := by decide +kernel
private lemma chi101_chunk_041_sum : rowSum rowExp chi101_chunk_041 = 1052 := by decide +kernel
private lemma chi101_chunk_041_residue : rowResidue rowDigit chi101_chunk_041 = 12 := by decide +kernel
private lemma chi101_chunk_042_length : chi101_chunk_042.length = 256 := by decide +kernel
private lemma chi101_chunk_042_sum : rowSum rowExp chi101_chunk_042 = 1052 := by decide +kernel
private lemma chi101_chunk_042_residue : rowResidue rowDigit chi101_chunk_042 = 10 := by decide +kernel
private lemma chi101_chunk_043_length : chi101_chunk_043.length = 256 := by decide +kernel
private lemma chi101_chunk_043_sum : rowSum rowExp chi101_chunk_043 = 1051 := by decide +kernel
private lemma chi101_chunk_043_residue : rowResidue rowDigit chi101_chunk_043 = 13 := by decide +kernel
private lemma chi101_chunk_044_length : chi101_chunk_044.length = 256 := by decide +kernel
private lemma chi101_chunk_044_sum : rowSum rowExp chi101_chunk_044 = 1050 := by decide +kernel
private lemma chi101_chunk_044_residue : rowResidue rowDigit chi101_chunk_044 = 3 := by decide +kernel
private lemma chi101_chunk_045_length : chi101_chunk_045.length = 256 := by decide +kernel
private lemma chi101_chunk_045_sum : rowSum rowExp chi101_chunk_045 = 1056 := by decide +kernel
private lemma chi101_chunk_045_residue : rowResidue rowDigit chi101_chunk_045 = 4 := by decide +kernel
private lemma chi101_chunk_046_length : chi101_chunk_046.length = 256 := by decide +kernel
private lemma chi101_chunk_046_sum : rowSum rowExp chi101_chunk_046 = 1048 := by decide +kernel
private lemma chi101_chunk_046_residue : rowResidue rowDigit chi101_chunk_046 = 16 := by decide +kernel
private lemma chi101_chunk_047_length : chi101_chunk_047.length = 256 := by decide +kernel
private lemma chi101_chunk_047_sum : rowSum rowExp chi101_chunk_047 = 1046 := by decide +kernel
private lemma chi101_chunk_047_residue : rowResidue rowDigit chi101_chunk_047 = 6 := by decide +kernel
private lemma chi101_chunk_048_length : chi101_chunk_048.length = 256 := by decide +kernel
private lemma chi101_chunk_048_sum : rowSum rowExp chi101_chunk_048 = 1051 := by decide +kernel
private lemma chi101_chunk_048_residue : rowResidue rowDigit chi101_chunk_048 = 2 := by decide +kernel
private lemma chi101_chunk_049_length : chi101_chunk_049.length = 256 := by decide +kernel
private lemma chi101_chunk_049_sum : rowSum rowExp chi101_chunk_049 = 1049 := by decide +kernel
private lemma chi101_chunk_049_residue : rowResidue rowDigit chi101_chunk_049 = 12 := by decide +kernel
private lemma chi101_chunk_050_length : chi101_chunk_050.length = 256 := by decide +kernel
private lemma chi101_chunk_050_sum : rowSum rowExp chi101_chunk_050 = 1046 := by decide +kernel
private lemma chi101_chunk_050_residue : rowResidue rowDigit chi101_chunk_050 = 7 := by decide +kernel
private lemma chi101_chunk_051_length : chi101_chunk_051.length = 256 := by decide +kernel
private lemma chi101_chunk_051_sum : rowSum rowExp chi101_chunk_051 = 1043 := by decide +kernel
private lemma chi101_chunk_051_residue : rowResidue rowDigit chi101_chunk_051 = 1 := by decide +kernel
private lemma chi101_chunk_052_length : chi101_chunk_052.length = 256 := by decide +kernel
private lemma chi101_chunk_052_sum : rowSum rowExp chi101_chunk_052 = 1054 := by decide +kernel
private lemma chi101_chunk_052_residue : rowResidue rowDigit chi101_chunk_052 = 7 := by decide +kernel
private lemma chi101_chunk_053_length : chi101_chunk_053.length = 256 := by decide +kernel
private lemma chi101_chunk_053_sum : rowSum rowExp chi101_chunk_053 = 1044 := by decide +kernel
private lemma chi101_chunk_053_residue : rowResidue rowDigit chi101_chunk_053 = 12 := by decide +kernel
private lemma chi101_chunk_054_length : chi101_chunk_054.length = 256 := by decide +kernel
private lemma chi101_chunk_054_sum : rowSum rowExp chi101_chunk_054 = 1049 := by decide +kernel
private lemma chi101_chunk_054_residue : rowResidue rowDigit chi101_chunk_054 = 4 := by decide +kernel
private lemma chi101_chunk_055_length : chi101_chunk_055.length = 256 := by decide +kernel
private lemma chi101_chunk_055_sum : rowSum rowExp chi101_chunk_055 = 1045 := by decide +kernel
private lemma chi101_chunk_055_residue : rowResidue rowDigit chi101_chunk_055 = 10 := by decide +kernel
private lemma chi101_chunk_056_length : chi101_chunk_056.length = 256 := by decide +kernel
private lemma chi101_chunk_056_sum : rowSum rowExp chi101_chunk_056 = 1050 := by decide +kernel
private lemma chi101_chunk_056_residue : rowResidue rowDigit chi101_chunk_056 = 1 := by decide +kernel
private lemma chi101_chunk_057_length : chi101_chunk_057.length = 256 := by decide +kernel
private lemma chi101_chunk_057_sum : rowSum rowExp chi101_chunk_057 = 1054 := by decide +kernel
private lemma chi101_chunk_057_residue : rowResidue rowDigit chi101_chunk_057 = 15 := by decide +kernel
private lemma chi101_chunk_058_length : chi101_chunk_058.length = 256 := by decide +kernel
private lemma chi101_chunk_058_sum : rowSum rowExp chi101_chunk_058 = 1054 := by decide +kernel
private lemma chi101_chunk_058_residue : rowResidue rowDigit chi101_chunk_058 = 11 := by decide +kernel
private lemma chi101_chunk_059_length : chi101_chunk_059.length = 256 := by decide +kernel
private lemma chi101_chunk_059_sum : rowSum rowExp chi101_chunk_059 = 1054 := by decide +kernel
private lemma chi101_chunk_059_residue : rowResidue rowDigit chi101_chunk_059 = 7 := by decide +kernel
private lemma chi101_chunk_060_length : chi101_chunk_060.length = 256 := by decide +kernel
private lemma chi101_chunk_060_sum : rowSum rowExp chi101_chunk_060 = 1048 := by decide +kernel
private lemma chi101_chunk_060_residue : rowResidue rowDigit chi101_chunk_060 = 10 := by decide +kernel
private lemma chi101_chunk_061_length : chi101_chunk_061.length = 256 := by decide +kernel
private lemma chi101_chunk_061_sum : rowSum rowExp chi101_chunk_061 = 1042 := by decide +kernel
private lemma chi101_chunk_061_residue : rowResidue rowDigit chi101_chunk_061 = 5 := by decide +kernel
private lemma chi101_chunk_062_length : chi101_chunk_062.length = 256 := by decide +kernel
private lemma chi101_chunk_062_sum : rowSum rowExp chi101_chunk_062 = 1051 := by decide +kernel
private lemma chi101_chunk_062_residue : rowResidue rowDigit chi101_chunk_062 = 12 := by decide +kernel
private lemma chi101_chunk_063_length : chi101_chunk_063.length = 256 := by decide +kernel
private lemma chi101_chunk_063_sum : rowSum rowExp chi101_chunk_063 = 1052 := by decide +kernel
private lemma chi101_chunk_063_residue : rowResidue rowDigit chi101_chunk_063 = 6 := by decide +kernel
private lemma chi101_chunk_064_length : chi101_chunk_064.length = 256 := by decide +kernel
private lemma chi101_chunk_064_sum : rowSum rowExp chi101_chunk_064 = 1052 := by decide +kernel
private lemma chi101_chunk_064_residue : rowResidue rowDigit chi101_chunk_064 = 6 := by decide +kernel
private lemma chi101_chunk_065_length : chi101_chunk_065.length = 256 := by decide +kernel
private lemma chi101_chunk_065_sum : rowSum rowExp chi101_chunk_065 = 1051 := by decide +kernel
private lemma chi101_chunk_065_residue : rowResidue rowDigit chi101_chunk_065 = 13 := by decide +kernel
private lemma chi101_chunk_066_length : chi101_chunk_066.length = 256 := by decide +kernel
private lemma chi101_chunk_066_sum : rowSum rowExp chi101_chunk_066 = 1062 := by decide +kernel
private lemma chi101_chunk_066_residue : rowResidue rowDigit chi101_chunk_066 = 14 := by decide +kernel
private lemma chi101_chunk_067_length : chi101_chunk_067.length = 256 := by decide +kernel
private lemma chi101_chunk_067_sum : rowSum rowExp chi101_chunk_067 = 1054 := by decide +kernel
private lemma chi101_chunk_067_residue : rowResidue rowDigit chi101_chunk_067 = 3 := by decide +kernel
private lemma chi101_chunk_068_length : chi101_chunk_068.length = 256 := by decide +kernel
private lemma chi101_chunk_068_sum : rowSum rowExp chi101_chunk_068 = 1050 := by decide +kernel
private lemma chi101_chunk_068_residue : rowResidue rowDigit chi101_chunk_068 = 1 := by decide +kernel
private lemma chi101_chunk_069_length : chi101_chunk_069.length = 256 := by decide +kernel
private lemma chi101_chunk_069_sum : rowSum rowExp chi101_chunk_069 = 1055 := by decide +kernel
private lemma chi101_chunk_069_residue : rowResidue rowDigit chi101_chunk_069 = 1 := by decide +kernel
private lemma chi101_chunk_070_length : chi101_chunk_070.length = 256 := by decide +kernel
private lemma chi101_chunk_070_sum : rowSum rowExp chi101_chunk_070 = 1061 := by decide +kernel
private lemma chi101_chunk_070_residue : rowResidue rowDigit chi101_chunk_070 = 5 := by decide +kernel
private lemma chi101_chunk_071_length : chi101_chunk_071.length = 256 := by decide +kernel
private lemma chi101_chunk_071_sum : rowSum rowExp chi101_chunk_071 = 1049 := by decide +kernel
private lemma chi101_chunk_071_residue : rowResidue rowDigit chi101_chunk_071 = 9 := by decide +kernel
private lemma chi101_chunk_072_length : chi101_chunk_072.length = 256 := by decide +kernel
private lemma chi101_chunk_072_sum : rowSum rowExp chi101_chunk_072 = 1055 := by decide +kernel
private lemma chi101_chunk_072_residue : rowResidue rowDigit chi101_chunk_072 = 4 := by decide +kernel
private lemma chi101_chunk_073_length : chi101_chunk_073.length = 256 := by decide +kernel
private lemma chi101_chunk_073_sum : rowSum rowExp chi101_chunk_073 = 1050 := by decide +kernel
private lemma chi101_chunk_073_residue : rowResidue rowDigit chi101_chunk_073 = 1 := by decide +kernel
private lemma chi101_chunk_074_length : chi101_chunk_074.length = 256 := by decide +kernel
private lemma chi101_chunk_074_sum : rowSum rowExp chi101_chunk_074 = 1055 := by decide +kernel
private lemma chi101_chunk_074_residue : rowResidue rowDigit chi101_chunk_074 = 1 := by decide +kernel
private lemma chi101_chunk_075_length : chi101_chunk_075.length = 256 := by decide +kernel
private lemma chi101_chunk_075_sum : rowSum rowExp chi101_chunk_075 = 1062 := by decide +kernel
private lemma chi101_chunk_075_residue : rowResidue rowDigit chi101_chunk_075 = 10 := by decide +kernel
private lemma chi101_chunk_076_length : chi101_chunk_076.length = 256 := by decide +kernel
private lemma chi101_chunk_076_sum : rowSum rowExp chi101_chunk_076 = 1056 := by decide +kernel
private lemma chi101_chunk_076_residue : rowResidue rowDigit chi101_chunk_076 = 9 := by decide +kernel
private lemma chi101_chunk_077_length : chi101_chunk_077.length = 256 := by decide +kernel
private lemma chi101_chunk_077_sum : rowSum rowExp chi101_chunk_077 = 1050 := by decide +kernel
private lemma chi101_chunk_077_residue : rowResidue rowDigit chi101_chunk_077 = 12 := by decide +kernel
private lemma chi101_chunk_078_length : chi101_chunk_078.length = 256 := by decide +kernel
private lemma chi101_chunk_078_sum : rowSum rowExp chi101_chunk_078 = 1055 := by decide +kernel
private lemma chi101_chunk_078_residue : rowResidue rowDigit chi101_chunk_078 = 5 := by decide +kernel
private lemma chi101_chunk_079_length : chi101_chunk_079.length = 256 := by decide +kernel
private lemma chi101_chunk_079_sum : rowSum rowExp chi101_chunk_079 = 1053 := by decide +kernel
private lemma chi101_chunk_079_residue : rowResidue rowDigit chi101_chunk_079 = 7 := by decide +kernel
private lemma chi101_chunk_080_length : chi101_chunk_080.length = 256 := by decide +kernel
private lemma chi101_chunk_080_sum : rowSum rowExp chi101_chunk_080 = 1050 := by decide +kernel
private lemma chi101_chunk_080_residue : rowResidue rowDigit chi101_chunk_080 = 3 := by decide +kernel
private lemma chi101_chunk_081_length : chi101_chunk_081.length = 256 := by decide +kernel
private lemma chi101_chunk_081_sum : rowSum rowExp chi101_chunk_081 = 1058 := by decide +kernel
private lemma chi101_chunk_081_residue : rowResidue rowDigit chi101_chunk_081 = 3 := by decide +kernel
private lemma chi101_chunk_082_length : chi101_chunk_082.length = 256 := by decide +kernel
private lemma chi101_chunk_082_sum : rowSum rowExp chi101_chunk_082 = 1056 := by decide +kernel
private lemma chi101_chunk_082_residue : rowResidue rowDigit chi101_chunk_082 = 3 := by decide +kernel
private lemma chi101_chunk_083_length : chi101_chunk_083.length = 256 := by decide +kernel
private lemma chi101_chunk_083_sum : rowSum rowExp chi101_chunk_083 = 1050 := by decide +kernel
private lemma chi101_chunk_083_residue : rowResidue rowDigit chi101_chunk_083 = 3 := by decide +kernel
private lemma chi101_chunk_084_length : chi101_chunk_084.length = 256 := by decide +kernel
private lemma chi101_chunk_084_sum : rowSum rowExp chi101_chunk_084 = 1058 := by decide +kernel
private lemma chi101_chunk_084_residue : rowResidue rowDigit chi101_chunk_084 = 5 := by decide +kernel
private lemma chi101_chunk_085_length : chi101_chunk_085.length = 256 := by decide +kernel
private lemma chi101_chunk_085_sum : rowSum rowExp chi101_chunk_085 = 1053 := by decide +kernel
private lemma chi101_chunk_085_residue : rowResidue rowDigit chi101_chunk_085 = 2 := by decide +kernel
private lemma chi101_chunk_086_length : chi101_chunk_086.length = 256 := by decide +kernel
private lemma chi101_chunk_086_sum : rowSum rowExp chi101_chunk_086 = 1052 := by decide +kernel
private lemma chi101_chunk_086_residue : rowResidue rowDigit chi101_chunk_086 = 12 := by decide +kernel
private lemma chi101_chunk_087_length : chi101_chunk_087.length = 256 := by decide +kernel
private lemma chi101_chunk_087_sum : rowSum rowExp chi101_chunk_087 = 1059 := by decide +kernel
private lemma chi101_chunk_087_residue : rowResidue rowDigit chi101_chunk_087 = 8 := by decide +kernel
private lemma chi101_chunk_088_length : chi101_chunk_088.length = 256 := by decide +kernel
private lemma chi101_chunk_088_sum : rowSum rowExp chi101_chunk_088 = 1051 := by decide +kernel
private lemma chi101_chunk_088_residue : rowResidue rowDigit chi101_chunk_088 = 7 := by decide +kernel
private lemma chi101_chunk_089_length : chi101_chunk_089.length = 256 := by decide +kernel
private lemma chi101_chunk_089_sum : rowSum rowExp chi101_chunk_089 = 1047 := by decide +kernel
private lemma chi101_chunk_089_residue : rowResidue rowDigit chi101_chunk_089 = 14 := by decide +kernel
private lemma chi101_chunk_090_length : chi101_chunk_090.length = 256 := by decide +kernel
private lemma chi101_chunk_090_sum : rowSum rowExp chi101_chunk_090 = 1060 := by decide +kernel
private lemma chi101_chunk_090_residue : rowResidue rowDigit chi101_chunk_090 = 4 := by decide +kernel
private lemma chi101_chunk_091_length : chi101_chunk_091.length = 256 := by decide +kernel
private lemma chi101_chunk_091_sum : rowSum rowExp chi101_chunk_091 = 1057 := by decide +kernel
private lemma chi101_chunk_091_residue : rowResidue rowDigit chi101_chunk_091 = 11 := by decide +kernel
private lemma chi101_chunk_092_length : chi101_chunk_092.length = 256 := by decide +kernel
private lemma chi101_chunk_092_sum : rowSum rowExp chi101_chunk_092 = 1050 := by decide +kernel
private lemma chi101_chunk_092_residue : rowResidue rowDigit chi101_chunk_092 = 12 := by decide +kernel
private lemma chi101_chunk_093_length : chi101_chunk_093.length = 256 := by decide +kernel
private lemma chi101_chunk_093_sum : rowSum rowExp chi101_chunk_093 = 1054 := by decide +kernel
private lemma chi101_chunk_093_residue : rowResidue rowDigit chi101_chunk_093 = 2 := by decide +kernel
private lemma chi101_chunk_094_length : chi101_chunk_094.length = 256 := by decide +kernel
private lemma chi101_chunk_094_sum : rowSum rowExp chi101_chunk_094 = 1051 := by decide +kernel
private lemma chi101_chunk_094_residue : rowResidue rowDigit chi101_chunk_094 = 12 := by decide +kernel
private lemma chi101_chunk_095_length : chi101_chunk_095.length = 256 := by decide +kernel
private lemma chi101_chunk_095_sum : rowSum rowExp chi101_chunk_095 = 1052 := by decide +kernel
private lemma chi101_chunk_095_residue : rowResidue rowDigit chi101_chunk_095 = 13 := by decide +kernel
private lemma chi101_chunk_096_length : chi101_chunk_096.length = 256 := by decide +kernel
private lemma chi101_chunk_096_sum : rowSum rowExp chi101_chunk_096 = 1055 := by decide +kernel
private lemma chi101_chunk_096_residue : rowResidue rowDigit chi101_chunk_096 = 8 := by decide +kernel
private lemma chi101_chunk_097_length : chi101_chunk_097.length = 256 := by decide +kernel
private lemma chi101_chunk_097_sum : rowSum rowExp chi101_chunk_097 = 1050 := by decide +kernel
private lemma chi101_chunk_097_residue : rowResidue rowDigit chi101_chunk_097 = 6 := by decide +kernel
private lemma chi101_chunk_098_length : chi101_chunk_098.length = 256 := by decide +kernel
private lemma chi101_chunk_098_sum : rowSum rowExp chi101_chunk_098 = 1056 := by decide +kernel
private lemma chi101_chunk_098_residue : rowResidue rowDigit chi101_chunk_098 = 7 := by decide +kernel
private lemma chi101_chunk_099_length : chi101_chunk_099.length = 256 := by decide +kernel
private lemma chi101_chunk_099_sum : rowSum rowExp chi101_chunk_099 = 1061 := by decide +kernel
private lemma chi101_chunk_099_residue : rowResidue rowDigit chi101_chunk_099 = 12 := by decide +kernel
private lemma chi101_chunk_100_length : chi101_chunk_100.length = 256 := by decide +kernel
private lemma chi101_chunk_100_sum : rowSum rowExp chi101_chunk_100 = 1054 := by decide +kernel
private lemma chi101_chunk_100_residue : rowResidue rowDigit chi101_chunk_100 = 3 := by decide +kernel
private lemma chi101_chunk_101_length : chi101_chunk_101.length = 256 := by decide +kernel
private lemma chi101_chunk_101_sum : rowSum rowExp chi101_chunk_101 = 1058 := by decide +kernel
private lemma chi101_chunk_101_residue : rowResidue rowDigit chi101_chunk_101 = 7 := by decide +kernel
private lemma chi101_chunk_102_length : chi101_chunk_102.length = 256 := by decide +kernel
private lemma chi101_chunk_102_sum : rowSum rowExp chi101_chunk_102 = 1054 := by decide +kernel
private lemma chi101_chunk_102_residue : rowResidue rowDigit chi101_chunk_102 = 10 := by decide +kernel
private lemma chi101_chunk_103_length : chi101_chunk_103.length = 256 := by decide +kernel
private lemma chi101_chunk_103_sum : rowSum rowExp chi101_chunk_103 = 1057 := by decide +kernel
private lemma chi101_chunk_103_residue : rowResidue rowDigit chi101_chunk_103 = 10 := by decide +kernel
private lemma chi101_chunk_104_length : chi101_chunk_104.length = 256 := by decide +kernel
private lemma chi101_chunk_104_sum : rowSum rowExp chi101_chunk_104 = 1049 := by decide +kernel
private lemma chi101_chunk_104_residue : rowResidue rowDigit chi101_chunk_104 = 7 := by decide +kernel
private lemma chi101_chunk_105_length : chi101_chunk_105.length = 256 := by decide +kernel
private lemma chi101_chunk_105_sum : rowSum rowExp chi101_chunk_105 = 1051 := by decide +kernel
private lemma chi101_chunk_105_residue : rowResidue rowDigit chi101_chunk_105 = 5 := by decide +kernel
private lemma chi101_chunk_106_length : chi101_chunk_106.length = 256 := by decide +kernel
private lemma chi101_chunk_106_sum : rowSum rowExp chi101_chunk_106 = 1037 := by decide +kernel
private lemma chi101_chunk_106_residue : rowResidue rowDigit chi101_chunk_106 = 4 := by decide +kernel
private lemma chi101_chunk_107_length : chi101_chunk_107.length = 256 := by decide +kernel
private lemma chi101_chunk_107_sum : rowSum rowExp chi101_chunk_107 = 1043 := by decide +kernel
private lemma chi101_chunk_107_residue : rowResidue rowDigit chi101_chunk_107 = 4 := by decide +kernel
private lemma chi101_chunk_108_length : chi101_chunk_108.length = 256 := by decide +kernel
private lemma chi101_chunk_108_sum : rowSum rowExp chi101_chunk_108 = 1052 := by decide +kernel
private lemma chi101_chunk_108_residue : rowResidue rowDigit chi101_chunk_108 = 6 := by decide +kernel
private lemma chi101_chunk_109_length : chi101_chunk_109.length = 256 := by decide +kernel
private lemma chi101_chunk_109_sum : rowSum rowExp chi101_chunk_109 = 1050 := by decide +kernel
private lemma chi101_chunk_109_residue : rowResidue rowDigit chi101_chunk_109 = 14 := by decide +kernel
private lemma chi101_chunk_110_length : chi101_chunk_110.length = 256 := by decide +kernel
private lemma chi101_chunk_110_sum : rowSum rowExp chi101_chunk_110 = 1047 := by decide +kernel
private lemma chi101_chunk_110_residue : rowResidue rowDigit chi101_chunk_110 = 3 := by decide +kernel
private lemma chi101_chunk_111_length : chi101_chunk_111.length = 256 := by decide +kernel
private lemma chi101_chunk_111_sum : rowSum rowExp chi101_chunk_111 = 1060 := by decide +kernel
private lemma chi101_chunk_111_residue : rowResidue rowDigit chi101_chunk_111 = 3 := by decide +kernel
private lemma chi101_chunk_112_length : chi101_chunk_112.length = 256 := by decide +kernel
private lemma chi101_chunk_112_sum : rowSum rowExp chi101_chunk_112 = 1049 := by decide +kernel
private lemma chi101_chunk_112_residue : rowResidue rowDigit chi101_chunk_112 = 6 := by decide +kernel
private lemma chi101_chunk_113_length : chi101_chunk_113.length = 256 := by decide +kernel
private lemma chi101_chunk_113_sum : rowSum rowExp chi101_chunk_113 = 1053 := by decide +kernel
private lemma chi101_chunk_113_residue : rowResidue rowDigit chi101_chunk_113 = 6 := by decide +kernel
private lemma chi101_chunk_114_length : chi101_chunk_114.length = 256 := by decide +kernel
private lemma chi101_chunk_114_sum : rowSum rowExp chi101_chunk_114 = 1052 := by decide +kernel
private lemma chi101_chunk_114_residue : rowResidue rowDigit chi101_chunk_114 = 12 := by decide +kernel
private lemma chi101_chunk_115_length : chi101_chunk_115.length = 256 := by decide +kernel
private lemma chi101_chunk_115_sum : rowSum rowExp chi101_chunk_115 = 1050 := by decide +kernel
private lemma chi101_chunk_115_residue : rowResidue rowDigit chi101_chunk_115 = 9 := by decide +kernel
private lemma chi101_chunk_116_length : chi101_chunk_116.length = 256 := by decide +kernel
private lemma chi101_chunk_116_sum : rowSum rowExp chi101_chunk_116 = 1048 := by decide +kernel
private lemma chi101_chunk_116_residue : rowResidue rowDigit chi101_chunk_116 = 2 := by decide +kernel
private lemma chi101_chunk_117_length : chi101_chunk_117.length = 256 := by decide +kernel
private lemma chi101_chunk_117_sum : rowSum rowExp chi101_chunk_117 = 1051 := by decide +kernel
private lemma chi101_chunk_117_residue : rowResidue rowDigit chi101_chunk_117 = 10 := by decide +kernel
private lemma chi101_chunk_118_length : chi101_chunk_118.length = 256 := by decide +kernel
private lemma chi101_chunk_118_sum : rowSum rowExp chi101_chunk_118 = 1044 := by decide +kernel
private lemma chi101_chunk_118_residue : rowResidue rowDigit chi101_chunk_118 = 4 := by decide +kernel
private lemma chi101_chunk_119_length : chi101_chunk_119.length = 256 := by decide +kernel
private lemma chi101_chunk_119_sum : rowSum rowExp chi101_chunk_119 = 1055 := by decide +kernel
private lemma chi101_chunk_119_residue : rowResidue rowDigit chi101_chunk_119 = 2 := by decide +kernel
private lemma chi101_chunk_120_length : chi101_chunk_120.length = 256 := by decide +kernel
private lemma chi101_chunk_120_sum : rowSum rowExp chi101_chunk_120 = 1062 := by decide +kernel
private lemma chi101_chunk_120_residue : rowResidue rowDigit chi101_chunk_120 = 5 := by decide +kernel
private lemma chi101_chunk_121_length : chi101_chunk_121.length = 256 := by decide +kernel
private lemma chi101_chunk_121_sum : rowSum rowExp chi101_chunk_121 = 1067 := by decide +kernel
private lemma chi101_chunk_121_residue : rowResidue rowDigit chi101_chunk_121 = 1 := by decide +kernel
private lemma chi101_chunk_122_length : chi101_chunk_122.length = 256 := by decide +kernel
private lemma chi101_chunk_122_sum : rowSum rowExp chi101_chunk_122 = 1051 := by decide +kernel
private lemma chi101_chunk_122_residue : rowResidue rowDigit chi101_chunk_122 = 2 := by decide +kernel
private lemma chi101_chunk_123_length : chi101_chunk_123.length = 256 := by decide +kernel
private lemma chi101_chunk_123_sum : rowSum rowExp chi101_chunk_123 = 1046 := by decide +kernel
private lemma chi101_chunk_123_residue : rowResidue rowDigit chi101_chunk_123 = 15 := by decide +kernel
private lemma chi101_chunk_124_length : chi101_chunk_124.length = 256 := by decide +kernel
private lemma chi101_chunk_124_sum : rowSum rowExp chi101_chunk_124 = 1054 := by decide +kernel
private lemma chi101_chunk_124_residue : rowResidue rowDigit chi101_chunk_124 = 3 := by decide +kernel
private lemma chi101_chunk_125_length : chi101_chunk_125.length = 256 := by decide +kernel
private lemma chi101_chunk_125_sum : rowSum rowExp chi101_chunk_125 = 1053 := by decide +kernel
private lemma chi101_chunk_125_residue : rowResidue rowDigit chi101_chunk_125 = 15 := by decide +kernel
private lemma chi101_chunk_126_length : chi101_chunk_126.length = 256 := by decide +kernel
private lemma chi101_chunk_126_sum : rowSum rowExp chi101_chunk_126 = 1048 := by decide +kernel
private lemma chi101_chunk_126_residue : rowResidue rowDigit chi101_chunk_126 = 13 := by decide +kernel
private lemma chi101_chunk_127_length : chi101_chunk_127.length = 256 := by decide +kernel
private lemma chi101_chunk_127_sum : rowSum rowExp chi101_chunk_127 = 1048 := by decide +kernel
private lemma chi101_chunk_127_residue : rowResidue rowDigit chi101_chunk_127 = 5 := by decide +kernel
private lemma chi101_chunk_128_length : chi101_chunk_128.length = 256 := by decide +kernel
private lemma chi101_chunk_128_sum : rowSum rowExp chi101_chunk_128 = 1045 := by decide +kernel
private lemma chi101_chunk_128_residue : rowResidue rowDigit chi101_chunk_128 = 13 := by decide +kernel
private lemma chi101_chunk_129_length : chi101_chunk_129.length = 256 := by decide +kernel
private lemma chi101_chunk_129_sum : rowSum rowExp chi101_chunk_129 = 1062 := by decide +kernel
private lemma chi101_chunk_129_residue : rowResidue rowDigit chi101_chunk_129 = 1 := by decide +kernel
private lemma chi101_chunk_130_length : chi101_chunk_130.length = 256 := by decide +kernel
private lemma chi101_chunk_130_sum : rowSum rowExp chi101_chunk_130 = 1061 := by decide +kernel
private lemma chi101_chunk_130_residue : rowResidue rowDigit chi101_chunk_130 = 8 := by decide +kernel
private lemma chi101_chunk_131_length : chi101_chunk_131.length = 256 := by decide +kernel
private lemma chi101_chunk_131_sum : rowSum rowExp chi101_chunk_131 = 1047 := by decide +kernel
private lemma chi101_chunk_131_residue : rowResidue rowDigit chi101_chunk_131 = 4 := by decide +kernel
private lemma chi101_chunk_132_length : chi101_chunk_132.length = 256 := by decide +kernel
private lemma chi101_chunk_132_sum : rowSum rowExp chi101_chunk_132 = 1051 := by decide +kernel
private lemma chi101_chunk_132_residue : rowResidue rowDigit chi101_chunk_132 = 10 := by decide +kernel
private lemma chi101_chunk_133_length : chi101_chunk_133.length = 256 := by decide +kernel
private lemma chi101_chunk_133_sum : rowSum rowExp chi101_chunk_133 = 1052 := by decide +kernel
private lemma chi101_chunk_133_residue : rowResidue rowDigit chi101_chunk_133 = 9 := by decide +kernel
private lemma chi101_chunk_134_length : chi101_chunk_134.length = 256 := by decide +kernel
private lemma chi101_chunk_134_sum : rowSum rowExp chi101_chunk_134 = 1044 := by decide +kernel
private lemma chi101_chunk_134_residue : rowResidue rowDigit chi101_chunk_134 = 12 := by decide +kernel
private lemma chi101_chunk_135_length : chi101_chunk_135.length = 256 := by decide +kernel
private lemma chi101_chunk_135_sum : rowSum rowExp chi101_chunk_135 = 1058 := by decide +kernel
private lemma chi101_chunk_135_residue : rowResidue rowDigit chi101_chunk_135 = 9 := by decide +kernel
private lemma chi101_chunk_136_length : chi101_chunk_136.length = 256 := by decide +kernel
private lemma chi101_chunk_136_sum : rowSum rowExp chi101_chunk_136 = 1052 := by decide +kernel
private lemma chi101_chunk_136_residue : rowResidue rowDigit chi101_chunk_136 = 10 := by decide +kernel
private lemma chi101_chunk_137_length : chi101_chunk_137.length = 256 := by decide +kernel
private lemma chi101_chunk_137_sum : rowSum rowExp chi101_chunk_137 = 1054 := by decide +kernel
private lemma chi101_chunk_137_residue : rowResidue rowDigit chi101_chunk_137 = 12 := by decide +kernel
private lemma chi101_chunk_138_length : chi101_chunk_138.length = 256 := by decide +kernel
private lemma chi101_chunk_138_sum : rowSum rowExp chi101_chunk_138 = 1054 := by decide +kernel
private lemma chi101_chunk_138_residue : rowResidue rowDigit chi101_chunk_138 = 4 := by decide +kernel
private lemma chi101_chunk_139_length : chi101_chunk_139.length = 256 := by decide +kernel
private lemma chi101_chunk_139_sum : rowSum rowExp chi101_chunk_139 = 1047 := by decide +kernel
private lemma chi101_chunk_139_residue : rowResidue rowDigit chi101_chunk_139 = 10 := by decide +kernel
private lemma chi101_chunk_140_length : chi101_chunk_140.length = 256 := by decide +kernel
private lemma chi101_chunk_140_sum : rowSum rowExp chi101_chunk_140 = 1058 := by decide +kernel
private lemma chi101_chunk_140_residue : rowResidue rowDigit chi101_chunk_140 = 10 := by decide +kernel
private lemma chi101_chunk_141_length : chi101_chunk_141.length = 256 := by decide +kernel
private lemma chi101_chunk_141_sum : rowSum rowExp chi101_chunk_141 = 1054 := by decide +kernel
private lemma chi101_chunk_141_residue : rowResidue rowDigit chi101_chunk_141 = 15 := by decide +kernel
private lemma chi101_chunk_142_length : chi101_chunk_142.length = 256 := by decide +kernel
private lemma chi101_chunk_142_sum : rowSum rowExp chi101_chunk_142 = 1047 := by decide +kernel
private lemma chi101_chunk_142_residue : rowResidue rowDigit chi101_chunk_142 = 4 := by decide +kernel
private lemma chi101_chunk_143_length : chi101_chunk_143.length = 256 := by decide +kernel
private lemma chi101_chunk_143_sum : rowSum rowExp chi101_chunk_143 = 1061 := by decide +kernel
private lemma chi101_chunk_143_residue : rowResidue rowDigit chi101_chunk_143 = 3 := by decide +kernel
private lemma chi101_chunk_144_length : chi101_chunk_144.length = 256 := by decide +kernel
private lemma chi101_chunk_144_sum : rowSum rowExp chi101_chunk_144 = 1057 := by decide +kernel
private lemma chi101_chunk_144_residue : rowResidue rowDigit chi101_chunk_144 = 1 := by decide +kernel
private lemma chi101_chunk_145_length : chi101_chunk_145.length = 256 := by decide +kernel
private lemma chi101_chunk_145_sum : rowSum rowExp chi101_chunk_145 = 1069 := by decide +kernel
private lemma chi101_chunk_145_residue : rowResidue rowDigit chi101_chunk_145 = 7 := by decide +kernel
private lemma chi101_chunk_146_length : chi101_chunk_146.length = 256 := by decide +kernel
private lemma chi101_chunk_146_sum : rowSum rowExp chi101_chunk_146 = 1057 := by decide +kernel
private lemma chi101_chunk_146_residue : rowResidue rowDigit chi101_chunk_146 = 16 := by decide +kernel
private lemma chi101_chunk_147_length : chi101_chunk_147.length = 256 := by decide +kernel
private lemma chi101_chunk_147_sum : rowSum rowExp chi101_chunk_147 = 1055 := by decide +kernel
private lemma chi101_chunk_147_residue : rowResidue rowDigit chi101_chunk_147 = 2 := by decide +kernel
private lemma chi101_chunk_148_length : chi101_chunk_148.length = 256 := by decide +kernel
private lemma chi101_chunk_148_sum : rowSum rowExp chi101_chunk_148 = 1046 := by decide +kernel
private lemma chi101_chunk_148_residue : rowResidue rowDigit chi101_chunk_148 = 3 := by decide +kernel
private lemma chi101_chunk_149_length : chi101_chunk_149.length = 256 := by decide +kernel
private lemma chi101_chunk_149_sum : rowSum rowExp chi101_chunk_149 = 1049 := by decide +kernel
private lemma chi101_chunk_149_residue : rowResidue rowDigit chi101_chunk_149 = 5 := by decide +kernel
private lemma chi101_chunk_150_length : chi101_chunk_150.length = 256 := by decide +kernel
private lemma chi101_chunk_150_sum : rowSum rowExp chi101_chunk_150 = 1047 := by decide +kernel
private lemma chi101_chunk_150_residue : rowResidue rowDigit chi101_chunk_150 = 1 := by decide +kernel
private lemma chi101_chunk_151_length : chi101_chunk_151.length = 256 := by decide +kernel
private lemma chi101_chunk_151_sum : rowSum rowExp chi101_chunk_151 = 1056 := by decide +kernel
private lemma chi101_chunk_151_residue : rowResidue rowDigit chi101_chunk_151 = 12 := by decide +kernel
private lemma chi101_chunk_152_length : chi101_chunk_152.length = 256 := by decide +kernel
private lemma chi101_chunk_152_sum : rowSum rowExp chi101_chunk_152 = 1054 := by decide +kernel
private lemma chi101_chunk_152_residue : rowResidue rowDigit chi101_chunk_152 = 13 := by decide +kernel
private lemma chi101_chunk_153_length : chi101_chunk_153.length = 256 := by decide +kernel
private lemma chi101_chunk_153_sum : rowSum rowExp chi101_chunk_153 = 1053 := by decide +kernel
private lemma chi101_chunk_153_residue : rowResidue rowDigit chi101_chunk_153 = 15 := by decide +kernel
private lemma chi101_chunk_154_length : chi101_chunk_154.length = 256 := by decide +kernel
private lemma chi101_chunk_154_sum : rowSum rowExp chi101_chunk_154 = 1047 := by decide +kernel
private lemma chi101_chunk_154_residue : rowResidue rowDigit chi101_chunk_154 = 4 := by decide +kernel
private lemma chi101_chunk_155_length : chi101_chunk_155.length = 256 := by decide +kernel
private lemma chi101_chunk_155_sum : rowSum rowExp chi101_chunk_155 = 1054 := by decide +kernel
private lemma chi101_chunk_155_residue : rowResidue rowDigit chi101_chunk_155 = 8 := by decide +kernel
private lemma chi101_chunk_156_length : chi101_chunk_156.length = 256 := by decide +kernel
private lemma chi101_chunk_156_sum : rowSum rowExp chi101_chunk_156 = 1052 := by decide +kernel
private lemma chi101_chunk_156_residue : rowResidue rowDigit chi101_chunk_156 = 7 := by decide +kernel
private lemma chi101_chunk_157_length : chi101_chunk_157.length = 10 := by decide +kernel
private lemma chi101_chunk_157_sum : rowSum rowExp chi101_chunk_157 = 42 := by decide +kernel
private lemma chi101_chunk_157_residue : rowResidue rowDigit chi101_chunk_157 = 1 := by decide +kernel

lemma root13_chi101_length : chi101_data.length = 2 * 20101 := by
  rw [chi101_data, rowLength_flatten]
  simp only [chi101_chunks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    chi101_chunk_000_length,
    chi101_chunk_001_length,
    chi101_chunk_002_length,
    chi101_chunk_003_length,
    chi101_chunk_004_length,
    chi101_chunk_005_length,
    chi101_chunk_006_length,
    chi101_chunk_007_length,
    chi101_chunk_008_length,
    chi101_chunk_009_length,
    chi101_chunk_010_length,
    chi101_chunk_011_length,
    chi101_chunk_012_length,
    chi101_chunk_013_length,
    chi101_chunk_014_length,
    chi101_chunk_015_length,
    chi101_chunk_016_length,
    chi101_chunk_017_length,
    chi101_chunk_018_length,
    chi101_chunk_019_length,
    chi101_chunk_020_length,
    chi101_chunk_021_length,
    chi101_chunk_022_length,
    chi101_chunk_023_length,
    chi101_chunk_024_length,
    chi101_chunk_025_length,
    chi101_chunk_026_length,
    chi101_chunk_027_length,
    chi101_chunk_028_length,
    chi101_chunk_029_length,
    chi101_chunk_030_length,
    chi101_chunk_031_length,
    chi101_chunk_032_length,
    chi101_chunk_033_length,
    chi101_chunk_034_length,
    chi101_chunk_035_length,
    chi101_chunk_036_length,
    chi101_chunk_037_length,
    chi101_chunk_038_length,
    chi101_chunk_039_length,
    chi101_chunk_040_length,
    chi101_chunk_041_length,
    chi101_chunk_042_length,
    chi101_chunk_043_length,
    chi101_chunk_044_length,
    chi101_chunk_045_length,
    chi101_chunk_046_length,
    chi101_chunk_047_length,
    chi101_chunk_048_length,
    chi101_chunk_049_length,
    chi101_chunk_050_length,
    chi101_chunk_051_length,
    chi101_chunk_052_length,
    chi101_chunk_053_length,
    chi101_chunk_054_length,
    chi101_chunk_055_length,
    chi101_chunk_056_length,
    chi101_chunk_057_length,
    chi101_chunk_058_length,
    chi101_chunk_059_length,
    chi101_chunk_060_length,
    chi101_chunk_061_length,
    chi101_chunk_062_length,
    chi101_chunk_063_length,
    chi101_chunk_064_length,
    chi101_chunk_065_length,
    chi101_chunk_066_length,
    chi101_chunk_067_length,
    chi101_chunk_068_length,
    chi101_chunk_069_length,
    chi101_chunk_070_length,
    chi101_chunk_071_length,
    chi101_chunk_072_length,
    chi101_chunk_073_length,
    chi101_chunk_074_length,
    chi101_chunk_075_length,
    chi101_chunk_076_length,
    chi101_chunk_077_length,
    chi101_chunk_078_length,
    chi101_chunk_079_length,
    chi101_chunk_080_length,
    chi101_chunk_081_length,
    chi101_chunk_082_length,
    chi101_chunk_083_length,
    chi101_chunk_084_length,
    chi101_chunk_085_length,
    chi101_chunk_086_length,
    chi101_chunk_087_length,
    chi101_chunk_088_length,
    chi101_chunk_089_length,
    chi101_chunk_090_length,
    chi101_chunk_091_length,
    chi101_chunk_092_length,
    chi101_chunk_093_length,
    chi101_chunk_094_length,
    chi101_chunk_095_length,
    chi101_chunk_096_length,
    chi101_chunk_097_length,
    chi101_chunk_098_length,
    chi101_chunk_099_length,
    chi101_chunk_100_length,
    chi101_chunk_101_length,
    chi101_chunk_102_length,
    chi101_chunk_103_length,
    chi101_chunk_104_length,
    chi101_chunk_105_length,
    chi101_chunk_106_length,
    chi101_chunk_107_length,
    chi101_chunk_108_length,
    chi101_chunk_109_length,
    chi101_chunk_110_length,
    chi101_chunk_111_length,
    chi101_chunk_112_length,
    chi101_chunk_113_length,
    chi101_chunk_114_length,
    chi101_chunk_115_length,
    chi101_chunk_116_length,
    chi101_chunk_117_length,
    chi101_chunk_118_length,
    chi101_chunk_119_length,
    chi101_chunk_120_length,
    chi101_chunk_121_length,
    chi101_chunk_122_length,
    chi101_chunk_123_length,
    chi101_chunk_124_length,
    chi101_chunk_125_length,
    chi101_chunk_126_length,
    chi101_chunk_127_length,
    chi101_chunk_128_length,
    chi101_chunk_129_length,
    chi101_chunk_130_length,
    chi101_chunk_131_length,
    chi101_chunk_132_length,
    chi101_chunk_133_length,
    chi101_chunk_134_length,
    chi101_chunk_135_length,
    chi101_chunk_136_length,
    chi101_chunk_137_length,
    chi101_chunk_138_length,
    chi101_chunk_139_length,
    chi101_chunk_140_length,
    chi101_chunk_141_length,
    chi101_chunk_142_length,
    chi101_chunk_143_length,
    chi101_chunk_144_length,
    chi101_chunk_145_length,
    chi101_chunk_146_length,
    chi101_chunk_147_length,
    chi101_chunk_148_length,
    chi101_chunk_149_length,
    chi101_chunk_150_length,
    chi101_chunk_151_length,
    chi101_chunk_152_length,
    chi101_chunk_153_length,
    chi101_chunk_154_length,
    chi101_chunk_155_length,
    chi101_chunk_156_length,
    chi101_chunk_157_length]
  decide +kernel

lemma root13_chi101_sum : rowSum rowExp chi101_data = 2 * 82637 := by
  rw [chi101_data, rowSum_flatten]
  simp only [chi101_chunks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    chi101_chunk_000_sum,
    chi101_chunk_001_sum,
    chi101_chunk_002_sum,
    chi101_chunk_003_sum,
    chi101_chunk_004_sum,
    chi101_chunk_005_sum,
    chi101_chunk_006_sum,
    chi101_chunk_007_sum,
    chi101_chunk_008_sum,
    chi101_chunk_009_sum,
    chi101_chunk_010_sum,
    chi101_chunk_011_sum,
    chi101_chunk_012_sum,
    chi101_chunk_013_sum,
    chi101_chunk_014_sum,
    chi101_chunk_015_sum,
    chi101_chunk_016_sum,
    chi101_chunk_017_sum,
    chi101_chunk_018_sum,
    chi101_chunk_019_sum,
    chi101_chunk_020_sum,
    chi101_chunk_021_sum,
    chi101_chunk_022_sum,
    chi101_chunk_023_sum,
    chi101_chunk_024_sum,
    chi101_chunk_025_sum,
    chi101_chunk_026_sum,
    chi101_chunk_027_sum,
    chi101_chunk_028_sum,
    chi101_chunk_029_sum,
    chi101_chunk_030_sum,
    chi101_chunk_031_sum,
    chi101_chunk_032_sum,
    chi101_chunk_033_sum,
    chi101_chunk_034_sum,
    chi101_chunk_035_sum,
    chi101_chunk_036_sum,
    chi101_chunk_037_sum,
    chi101_chunk_038_sum,
    chi101_chunk_039_sum,
    chi101_chunk_040_sum,
    chi101_chunk_041_sum,
    chi101_chunk_042_sum,
    chi101_chunk_043_sum,
    chi101_chunk_044_sum,
    chi101_chunk_045_sum,
    chi101_chunk_046_sum,
    chi101_chunk_047_sum,
    chi101_chunk_048_sum,
    chi101_chunk_049_sum,
    chi101_chunk_050_sum,
    chi101_chunk_051_sum,
    chi101_chunk_052_sum,
    chi101_chunk_053_sum,
    chi101_chunk_054_sum,
    chi101_chunk_055_sum,
    chi101_chunk_056_sum,
    chi101_chunk_057_sum,
    chi101_chunk_058_sum,
    chi101_chunk_059_sum,
    chi101_chunk_060_sum,
    chi101_chunk_061_sum,
    chi101_chunk_062_sum,
    chi101_chunk_063_sum,
    chi101_chunk_064_sum,
    chi101_chunk_065_sum,
    chi101_chunk_066_sum,
    chi101_chunk_067_sum,
    chi101_chunk_068_sum,
    chi101_chunk_069_sum,
    chi101_chunk_070_sum,
    chi101_chunk_071_sum,
    chi101_chunk_072_sum,
    chi101_chunk_073_sum,
    chi101_chunk_074_sum,
    chi101_chunk_075_sum,
    chi101_chunk_076_sum,
    chi101_chunk_077_sum,
    chi101_chunk_078_sum,
    chi101_chunk_079_sum,
    chi101_chunk_080_sum,
    chi101_chunk_081_sum,
    chi101_chunk_082_sum,
    chi101_chunk_083_sum,
    chi101_chunk_084_sum,
    chi101_chunk_085_sum,
    chi101_chunk_086_sum,
    chi101_chunk_087_sum,
    chi101_chunk_088_sum,
    chi101_chunk_089_sum,
    chi101_chunk_090_sum,
    chi101_chunk_091_sum,
    chi101_chunk_092_sum,
    chi101_chunk_093_sum,
    chi101_chunk_094_sum,
    chi101_chunk_095_sum,
    chi101_chunk_096_sum,
    chi101_chunk_097_sum,
    chi101_chunk_098_sum,
    chi101_chunk_099_sum,
    chi101_chunk_100_sum,
    chi101_chunk_101_sum,
    chi101_chunk_102_sum,
    chi101_chunk_103_sum,
    chi101_chunk_104_sum,
    chi101_chunk_105_sum,
    chi101_chunk_106_sum,
    chi101_chunk_107_sum,
    chi101_chunk_108_sum,
    chi101_chunk_109_sum,
    chi101_chunk_110_sum,
    chi101_chunk_111_sum,
    chi101_chunk_112_sum,
    chi101_chunk_113_sum,
    chi101_chunk_114_sum,
    chi101_chunk_115_sum,
    chi101_chunk_116_sum,
    chi101_chunk_117_sum,
    chi101_chunk_118_sum,
    chi101_chunk_119_sum,
    chi101_chunk_120_sum,
    chi101_chunk_121_sum,
    chi101_chunk_122_sum,
    chi101_chunk_123_sum,
    chi101_chunk_124_sum,
    chi101_chunk_125_sum,
    chi101_chunk_126_sum,
    chi101_chunk_127_sum,
    chi101_chunk_128_sum,
    chi101_chunk_129_sum,
    chi101_chunk_130_sum,
    chi101_chunk_131_sum,
    chi101_chunk_132_sum,
    chi101_chunk_133_sum,
    chi101_chunk_134_sum,
    chi101_chunk_135_sum,
    chi101_chunk_136_sum,
    chi101_chunk_137_sum,
    chi101_chunk_138_sum,
    chi101_chunk_139_sum,
    chi101_chunk_140_sum,
    chi101_chunk_141_sum,
    chi101_chunk_142_sum,
    chi101_chunk_143_sum,
    chi101_chunk_144_sum,
    chi101_chunk_145_sum,
    chi101_chunk_146_sum,
    chi101_chunk_147_sum,
    chi101_chunk_148_sum,
    chi101_chunk_149_sum,
    chi101_chunk_150_sum,
    chi101_chunk_151_sum,
    chi101_chunk_152_sum,
    chi101_chunk_153_sum,
    chi101_chunk_154_sum,
    chi101_chunk_155_sum,
    chi101_chunk_156_sum,
    chi101_chunk_157_sum]
  decide +kernel

lemma root13_chi101_residue : rowResidue rowDigit chi101_data = ((2 * 2 : ℤ) : ZMod 17) := by
  rw [chi101_data, rowResidue_flatten]
  simp only [chi101_chunks, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    chi101_chunk_000_residue,
    chi101_chunk_001_residue,
    chi101_chunk_002_residue,
    chi101_chunk_003_residue,
    chi101_chunk_004_residue,
    chi101_chunk_005_residue,
    chi101_chunk_006_residue,
    chi101_chunk_007_residue,
    chi101_chunk_008_residue,
    chi101_chunk_009_residue,
    chi101_chunk_010_residue,
    chi101_chunk_011_residue,
    chi101_chunk_012_residue,
    chi101_chunk_013_residue,
    chi101_chunk_014_residue,
    chi101_chunk_015_residue,
    chi101_chunk_016_residue,
    chi101_chunk_017_residue,
    chi101_chunk_018_residue,
    chi101_chunk_019_residue,
    chi101_chunk_020_residue,
    chi101_chunk_021_residue,
    chi101_chunk_022_residue,
    chi101_chunk_023_residue,
    chi101_chunk_024_residue,
    chi101_chunk_025_residue,
    chi101_chunk_026_residue,
    chi101_chunk_027_residue,
    chi101_chunk_028_residue,
    chi101_chunk_029_residue,
    chi101_chunk_030_residue,
    chi101_chunk_031_residue,
    chi101_chunk_032_residue,
    chi101_chunk_033_residue,
    chi101_chunk_034_residue,
    chi101_chunk_035_residue,
    chi101_chunk_036_residue,
    chi101_chunk_037_residue,
    chi101_chunk_038_residue,
    chi101_chunk_039_residue,
    chi101_chunk_040_residue,
    chi101_chunk_041_residue,
    chi101_chunk_042_residue,
    chi101_chunk_043_residue,
    chi101_chunk_044_residue,
    chi101_chunk_045_residue,
    chi101_chunk_046_residue,
    chi101_chunk_047_residue,
    chi101_chunk_048_residue,
    chi101_chunk_049_residue,
    chi101_chunk_050_residue,
    chi101_chunk_051_residue,
    chi101_chunk_052_residue,
    chi101_chunk_053_residue,
    chi101_chunk_054_residue,
    chi101_chunk_055_residue,
    chi101_chunk_056_residue,
    chi101_chunk_057_residue,
    chi101_chunk_058_residue,
    chi101_chunk_059_residue,
    chi101_chunk_060_residue,
    chi101_chunk_061_residue,
    chi101_chunk_062_residue,
    chi101_chunk_063_residue,
    chi101_chunk_064_residue,
    chi101_chunk_065_residue,
    chi101_chunk_066_residue,
    chi101_chunk_067_residue,
    chi101_chunk_068_residue,
    chi101_chunk_069_residue,
    chi101_chunk_070_residue,
    chi101_chunk_071_residue,
    chi101_chunk_072_residue,
    chi101_chunk_073_residue,
    chi101_chunk_074_residue,
    chi101_chunk_075_residue,
    chi101_chunk_076_residue,
    chi101_chunk_077_residue,
    chi101_chunk_078_residue,
    chi101_chunk_079_residue,
    chi101_chunk_080_residue,
    chi101_chunk_081_residue,
    chi101_chunk_082_residue,
    chi101_chunk_083_residue,
    chi101_chunk_084_residue,
    chi101_chunk_085_residue,
    chi101_chunk_086_residue,
    chi101_chunk_087_residue,
    chi101_chunk_088_residue,
    chi101_chunk_089_residue,
    chi101_chunk_090_residue,
    chi101_chunk_091_residue,
    chi101_chunk_092_residue,
    chi101_chunk_093_residue,
    chi101_chunk_094_residue,
    chi101_chunk_095_residue,
    chi101_chunk_096_residue,
    chi101_chunk_097_residue,
    chi101_chunk_098_residue,
    chi101_chunk_099_residue,
    chi101_chunk_100_residue,
    chi101_chunk_101_residue,
    chi101_chunk_102_residue,
    chi101_chunk_103_residue,
    chi101_chunk_104_residue,
    chi101_chunk_105_residue,
    chi101_chunk_106_residue,
    chi101_chunk_107_residue,
    chi101_chunk_108_residue,
    chi101_chunk_109_residue,
    chi101_chunk_110_residue,
    chi101_chunk_111_residue,
    chi101_chunk_112_residue,
    chi101_chunk_113_residue,
    chi101_chunk_114_residue,
    chi101_chunk_115_residue,
    chi101_chunk_116_residue,
    chi101_chunk_117_residue,
    chi101_chunk_118_residue,
    chi101_chunk_119_residue,
    chi101_chunk_120_residue,
    chi101_chunk_121_residue,
    chi101_chunk_122_residue,
    chi101_chunk_123_residue,
    chi101_chunk_124_residue,
    chi101_chunk_125_residue,
    chi101_chunk_126_residue,
    chi101_chunk_127_residue,
    chi101_chunk_128_residue,
    chi101_chunk_129_residue,
    chi101_chunk_130_residue,
    chi101_chunk_131_residue,
    chi101_chunk_132_residue,
    chi101_chunk_133_residue,
    chi101_chunk_134_residue,
    chi101_chunk_135_residue,
    chi101_chunk_136_residue,
    chi101_chunk_137_residue,
    chi101_chunk_138_residue,
    chi101_chunk_139_residue,
    chi101_chunk_140_residue,
    chi101_chunk_141_residue,
    chi101_chunk_142_residue,
    chi101_chunk_143_residue,
    chi101_chunk_144_residue,
    chi101_chunk_145_residue,
    chi101_chunk_146_residue,
    chi101_chunk_147_residue,
    chi101_chunk_148_residue,
    chi101_chunk_149_residue,
    chi101_chunk_150_residue,
    chi101_chunk_151_residue,
    chi101_chunk_152_residue,
    chi101_chunk_153_residue,
    chi101_chunk_154_residue,
    chi101_chunk_155_residue,
    chi101_chunk_156_residue,
    chi101_chunk_157_residue]
  decide +kernel

theorem root13_chi101_isSquare_at_w :
    IsSquare (algebraMap K28Cubic.K (New.LocField w)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K chi101_integral)) := by
  change IsSquare (loc w (integralProduct chi101_data))
  exact integralProduct_square w pi pi_mem pi_ne_zero pi_val two_not_mem seventeen_mem
    rowExp rowDigit chi101_data 82637 20101 2 9
    (fun x _ => row_congr x) root13_chi101_sum root13_chi101_length
    (by decide) root13_chi101_residue

#print axioms root13_chi101_isSquare_at_w
end SeventeenCertificate.Sol.Root13
