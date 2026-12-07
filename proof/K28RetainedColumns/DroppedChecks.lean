import K28RetainedColumns.DroppedData

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Elkies28.K28RetainedColumns.Checks

open Elkies28.FlatLead Elkies28.K28RetainedColumns

/-- Bound and inverse for each dropped index, and exclusion from retained columns. -/
def droppedOK (j : Nat) : Bool :=
  decide (droppedOriginalCode j < 92945 ∧
    droppedIndexCode (droppedOriginalCode j) = j) &&
  !FullData.ExactInput.allowed (droppedOriginalCode j)

/-- At every original index excluded from the retained map, recover its dropped index. -/
def droppedRoundTripCheck (c : Nat) : Bool :=
  if FullData.ExactInput.allowed c then true else
    decide (droppedIndexCode c < 307 ∧ droppedOriginalCode (droppedIndexCode c) = c)

theorem dropped_data_all : scan droppedOK 0 307 = true := by
  decide +kernel

private theorem leaf_000 : scan droppedRoundTripCheck 0 1024 = true := by
  decide +kernel

private theorem leaf_001 : scan droppedRoundTripCheck 1024 1024 = true := by
  decide +kernel

private theorem leaf_002 : scan droppedRoundTripCheck 2048 1024 = true := by
  decide +kernel

private theorem leaf_003 : scan droppedRoundTripCheck 3072 1024 = true := by
  decide +kernel

private theorem leaf_004 : scan droppedRoundTripCheck 4096 1024 = true := by
  decide +kernel

private theorem leaf_005 : scan droppedRoundTripCheck 5120 1024 = true := by
  decide +kernel

private theorem leaf_006 : scan droppedRoundTripCheck 6144 1024 = true := by
  decide +kernel

private theorem leaf_007 : scan droppedRoundTripCheck 7168 1024 = true := by
  decide +kernel

private theorem leaf_008 : scan droppedRoundTripCheck 8192 1024 = true := by
  decide +kernel

private theorem leaf_009 : scan droppedRoundTripCheck 9216 1024 = true := by
  decide +kernel

private theorem leaf_010 : scan droppedRoundTripCheck 10240 1024 = true := by
  decide +kernel

private theorem leaf_011 : scan droppedRoundTripCheck 11264 1024 = true := by
  decide +kernel

private theorem leaf_012 : scan droppedRoundTripCheck 12288 1024 = true := by
  decide +kernel

private theorem leaf_013 : scan droppedRoundTripCheck 13312 1024 = true := by
  decide +kernel

private theorem leaf_014 : scan droppedRoundTripCheck 14336 1024 = true := by
  decide +kernel

private theorem leaf_015 : scan droppedRoundTripCheck 15360 1024 = true := by
  decide +kernel

private theorem leaf_016 : scan droppedRoundTripCheck 16384 1024 = true := by
  decide +kernel

private theorem leaf_017 : scan droppedRoundTripCheck 17408 1024 = true := by
  decide +kernel

private theorem leaf_018 : scan droppedRoundTripCheck 18432 1024 = true := by
  decide +kernel

private theorem leaf_019 : scan droppedRoundTripCheck 19456 1024 = true := by
  decide +kernel

private theorem leaf_020 : scan droppedRoundTripCheck 20480 1024 = true := by
  decide +kernel

private theorem leaf_021 : scan droppedRoundTripCheck 21504 1024 = true := by
  decide +kernel

private theorem leaf_022 : scan droppedRoundTripCheck 22528 1024 = true := by
  decide +kernel

private theorem leaf_023 : scan droppedRoundTripCheck 23552 1024 = true := by
  decide +kernel

private theorem leaf_024 : scan droppedRoundTripCheck 24576 1024 = true := by
  decide +kernel

private theorem leaf_025 : scan droppedRoundTripCheck 25600 1024 = true := by
  decide +kernel

private theorem leaf_026 : scan droppedRoundTripCheck 26624 1024 = true := by
  decide +kernel

private theorem leaf_027 : scan droppedRoundTripCheck 27648 1024 = true := by
  decide +kernel

private theorem leaf_028 : scan droppedRoundTripCheck 28672 1024 = true := by
  decide +kernel

private theorem leaf_029 : scan droppedRoundTripCheck 29696 1024 = true := by
  decide +kernel

private theorem leaf_030 : scan droppedRoundTripCheck 30720 1024 = true := by
  decide +kernel

private theorem leaf_031 : scan droppedRoundTripCheck 31744 1024 = true := by
  decide +kernel

private theorem leaf_032 : scan droppedRoundTripCheck 32768 1024 = true := by
  decide +kernel

private theorem leaf_033 : scan droppedRoundTripCheck 33792 1024 = true := by
  decide +kernel

private theorem leaf_034 : scan droppedRoundTripCheck 34816 1024 = true := by
  decide +kernel

private theorem leaf_035 : scan droppedRoundTripCheck 35840 1024 = true := by
  decide +kernel

private theorem leaf_036 : scan droppedRoundTripCheck 36864 1024 = true := by
  decide +kernel

private theorem leaf_037 : scan droppedRoundTripCheck 37888 1024 = true := by
  decide +kernel

private theorem leaf_038 : scan droppedRoundTripCheck 38912 1024 = true := by
  decide +kernel

private theorem leaf_039 : scan droppedRoundTripCheck 39936 1024 = true := by
  decide +kernel

private theorem leaf_040 : scan droppedRoundTripCheck 40960 1024 = true := by
  decide +kernel

private theorem leaf_041 : scan droppedRoundTripCheck 41984 1024 = true := by
  decide +kernel

private theorem leaf_042 : scan droppedRoundTripCheck 43008 1024 = true := by
  decide +kernel

private theorem leaf_043 : scan droppedRoundTripCheck 44032 1024 = true := by
  decide +kernel

private theorem leaf_044 : scan droppedRoundTripCheck 45056 1024 = true := by
  decide +kernel

private theorem leaf_045 : scan droppedRoundTripCheck 46080 1024 = true := by
  decide +kernel

private theorem leaf_046 : scan droppedRoundTripCheck 47104 1024 = true := by
  decide +kernel

private theorem leaf_047 : scan droppedRoundTripCheck 48128 1024 = true := by
  decide +kernel

private theorem leaf_048 : scan droppedRoundTripCheck 49152 1024 = true := by
  decide +kernel

private theorem leaf_049 : scan droppedRoundTripCheck 50176 1024 = true := by
  decide +kernel

private theorem leaf_050 : scan droppedRoundTripCheck 51200 1024 = true := by
  decide +kernel

private theorem leaf_051 : scan droppedRoundTripCheck 52224 1024 = true := by
  decide +kernel

private theorem leaf_052 : scan droppedRoundTripCheck 53248 1024 = true := by
  decide +kernel

private theorem leaf_053 : scan droppedRoundTripCheck 54272 1024 = true := by
  decide +kernel

private theorem leaf_054 : scan droppedRoundTripCheck 55296 1024 = true := by
  decide +kernel

private theorem leaf_055 : scan droppedRoundTripCheck 56320 1024 = true := by
  decide +kernel

private theorem leaf_056 : scan droppedRoundTripCheck 57344 1024 = true := by
  decide +kernel

private theorem leaf_057 : scan droppedRoundTripCheck 58368 1024 = true := by
  decide +kernel

private theorem leaf_058 : scan droppedRoundTripCheck 59392 1024 = true := by
  decide +kernel

private theorem leaf_059 : scan droppedRoundTripCheck 60416 1024 = true := by
  decide +kernel

private theorem leaf_060 : scan droppedRoundTripCheck 61440 1024 = true := by
  decide +kernel

private theorem leaf_061 : scan droppedRoundTripCheck 62464 1024 = true := by
  decide +kernel

private theorem leaf_062 : scan droppedRoundTripCheck 63488 1024 = true := by
  decide +kernel

private theorem leaf_063 : scan droppedRoundTripCheck 64512 1024 = true := by
  decide +kernel

private theorem leaf_064 : scan droppedRoundTripCheck 65536 1024 = true := by
  decide +kernel

private theorem leaf_065 : scan droppedRoundTripCheck 66560 1024 = true := by
  decide +kernel

private theorem leaf_066 : scan droppedRoundTripCheck 67584 1024 = true := by
  decide +kernel

private theorem leaf_067 : scan droppedRoundTripCheck 68608 1024 = true := by
  decide +kernel

private theorem leaf_068 : scan droppedRoundTripCheck 69632 1024 = true := by
  decide +kernel

private theorem leaf_069 : scan droppedRoundTripCheck 70656 1024 = true := by
  decide +kernel

private theorem leaf_070 : scan droppedRoundTripCheck 71680 1024 = true := by
  decide +kernel

private theorem leaf_071 : scan droppedRoundTripCheck 72704 1024 = true := by
  decide +kernel

private theorem leaf_072 : scan droppedRoundTripCheck 73728 1024 = true := by
  decide +kernel

private theorem leaf_073 : scan droppedRoundTripCheck 74752 1024 = true := by
  decide +kernel

private theorem leaf_074 : scan droppedRoundTripCheck 75776 1024 = true := by
  decide +kernel

private theorem leaf_075 : scan droppedRoundTripCheck 76800 1024 = true := by
  decide +kernel

private theorem leaf_076 : scan droppedRoundTripCheck 77824 1024 = true := by
  decide +kernel

private theorem leaf_077 : scan droppedRoundTripCheck 78848 1024 = true := by
  decide +kernel

private theorem leaf_078 : scan droppedRoundTripCheck 79872 1024 = true := by
  decide +kernel

private theorem leaf_079 : scan droppedRoundTripCheck 80896 1024 = true := by
  decide +kernel

private theorem leaf_080 : scan droppedRoundTripCheck 81920 1024 = true := by
  decide +kernel

private theorem leaf_081 : scan droppedRoundTripCheck 82944 1024 = true := by
  decide +kernel

private theorem leaf_082 : scan droppedRoundTripCheck 83968 1024 = true := by
  decide +kernel

private theorem leaf_083 : scan droppedRoundTripCheck 84992 1024 = true := by
  decide +kernel

private theorem leaf_084 : scan droppedRoundTripCheck 86016 1024 = true := by
  decide +kernel

private theorem leaf_085 : scan droppedRoundTripCheck 87040 1024 = true := by
  decide +kernel

private theorem leaf_086 : scan droppedRoundTripCheck 88064 1024 = true := by
  decide +kernel

private theorem leaf_087 : scan droppedRoundTripCheck 89088 1024 = true := by
  decide +kernel

private theorem leaf_088 : scan droppedRoundTripCheck 90112 1024 = true := by
  decide +kernel

private theorem leaf_089 : scan droppedRoundTripCheck 91136 1024 = true := by
  decide +kernel

private theorem leaf_090 : scan droppedRoundTripCheck 92160 785 = true := by
  decide +kernel

private theorem join_000 : scan droppedRoundTripCheck 0 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_000 leaf_001

private theorem join_001 : scan droppedRoundTripCheck 2048 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_002 leaf_003

private theorem join_002 : scan droppedRoundTripCheck 4096 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_004 leaf_005

private theorem join_003 : scan droppedRoundTripCheck 6144 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_006 leaf_007

private theorem join_004 : scan droppedRoundTripCheck 8192 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_008 leaf_009

private theorem join_005 : scan droppedRoundTripCheck 10240 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_010 leaf_011

private theorem join_006 : scan droppedRoundTripCheck 12288 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_012 leaf_013

private theorem join_007 : scan droppedRoundTripCheck 14336 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_014 leaf_015

private theorem join_008 : scan droppedRoundTripCheck 16384 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_016 leaf_017

private theorem join_009 : scan droppedRoundTripCheck 18432 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_018 leaf_019

private theorem join_010 : scan droppedRoundTripCheck 20480 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_020 leaf_021

private theorem join_011 : scan droppedRoundTripCheck 22528 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_022 leaf_023

private theorem join_012 : scan droppedRoundTripCheck 24576 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_024 leaf_025

private theorem join_013 : scan droppedRoundTripCheck 26624 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_026 leaf_027

private theorem join_014 : scan droppedRoundTripCheck 28672 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_028 leaf_029

private theorem join_015 : scan droppedRoundTripCheck 30720 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_030 leaf_031

private theorem join_016 : scan droppedRoundTripCheck 32768 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_032 leaf_033

private theorem join_017 : scan droppedRoundTripCheck 34816 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_034 leaf_035

private theorem join_018 : scan droppedRoundTripCheck 36864 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_036 leaf_037

private theorem join_019 : scan droppedRoundTripCheck 38912 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_038 leaf_039

private theorem join_020 : scan droppedRoundTripCheck 40960 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_040 leaf_041

private theorem join_021 : scan droppedRoundTripCheck 43008 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_042 leaf_043

private theorem join_022 : scan droppedRoundTripCheck 45056 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_044 leaf_045

private theorem join_023 : scan droppedRoundTripCheck 47104 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_046 leaf_047

private theorem join_024 : scan droppedRoundTripCheck 49152 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_048 leaf_049

private theorem join_025 : scan droppedRoundTripCheck 51200 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_050 leaf_051

private theorem join_026 : scan droppedRoundTripCheck 53248 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_052 leaf_053

private theorem join_027 : scan droppedRoundTripCheck 55296 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_054 leaf_055

private theorem join_028 : scan droppedRoundTripCheck 57344 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_056 leaf_057

private theorem join_029 : scan droppedRoundTripCheck 59392 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_058 leaf_059

private theorem join_030 : scan droppedRoundTripCheck 61440 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_060 leaf_061

private theorem join_031 : scan droppedRoundTripCheck 63488 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_062 leaf_063

private theorem join_032 : scan droppedRoundTripCheck 65536 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_064 leaf_065

private theorem join_033 : scan droppedRoundTripCheck 67584 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_066 leaf_067

private theorem join_034 : scan droppedRoundTripCheck 69632 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_068 leaf_069

private theorem join_035 : scan droppedRoundTripCheck 71680 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_070 leaf_071

private theorem join_036 : scan droppedRoundTripCheck 73728 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_072 leaf_073

private theorem join_037 : scan droppedRoundTripCheck 75776 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_074 leaf_075

private theorem join_038 : scan droppedRoundTripCheck 77824 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_076 leaf_077

private theorem join_039 : scan droppedRoundTripCheck 79872 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_078 leaf_079

private theorem join_040 : scan droppedRoundTripCheck 81920 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_080 leaf_081

private theorem join_041 : scan droppedRoundTripCheck 83968 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_082 leaf_083

private theorem join_042 : scan droppedRoundTripCheck 86016 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_084 leaf_085

private theorem join_043 : scan droppedRoundTripCheck 88064 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_086 leaf_087

private theorem join_044 : scan droppedRoundTripCheck 90112 2048 = true :=
  scan_join (left := 1024) (right := 1024) leaf_088 leaf_089

private theorem join_045 : scan droppedRoundTripCheck 0 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_000 join_001

private theorem join_046 : scan droppedRoundTripCheck 4096 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_002 join_003

private theorem join_047 : scan droppedRoundTripCheck 8192 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_004 join_005

private theorem join_048 : scan droppedRoundTripCheck 12288 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_006 join_007

private theorem join_049 : scan droppedRoundTripCheck 16384 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_008 join_009

private theorem join_050 : scan droppedRoundTripCheck 20480 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_010 join_011

private theorem join_051 : scan droppedRoundTripCheck 24576 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_012 join_013

private theorem join_052 : scan droppedRoundTripCheck 28672 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_014 join_015

private theorem join_053 : scan droppedRoundTripCheck 32768 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_016 join_017

private theorem join_054 : scan droppedRoundTripCheck 36864 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_018 join_019

private theorem join_055 : scan droppedRoundTripCheck 40960 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_020 join_021

private theorem join_056 : scan droppedRoundTripCheck 45056 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_022 join_023

private theorem join_057 : scan droppedRoundTripCheck 49152 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_024 join_025

private theorem join_058 : scan droppedRoundTripCheck 53248 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_026 join_027

private theorem join_059 : scan droppedRoundTripCheck 57344 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_028 join_029

private theorem join_060 : scan droppedRoundTripCheck 61440 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_030 join_031

private theorem join_061 : scan droppedRoundTripCheck 65536 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_032 join_033

private theorem join_062 : scan droppedRoundTripCheck 69632 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_034 join_035

private theorem join_063 : scan droppedRoundTripCheck 73728 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_036 join_037

private theorem join_064 : scan droppedRoundTripCheck 77824 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_038 join_039

private theorem join_065 : scan droppedRoundTripCheck 81920 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_040 join_041

private theorem join_066 : scan droppedRoundTripCheck 86016 4096 = true :=
  scan_join (left := 2048) (right := 2048) join_042 join_043

private theorem join_067 : scan droppedRoundTripCheck 90112 2833 = true :=
  scan_join (left := 2048) (right := 785) join_044 leaf_090

private theorem join_068 : scan droppedRoundTripCheck 0 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_045 join_046

private theorem join_069 : scan droppedRoundTripCheck 8192 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_047 join_048

private theorem join_070 : scan droppedRoundTripCheck 16384 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_049 join_050

private theorem join_071 : scan droppedRoundTripCheck 24576 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_051 join_052

private theorem join_072 : scan droppedRoundTripCheck 32768 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_053 join_054

private theorem join_073 : scan droppedRoundTripCheck 40960 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_055 join_056

private theorem join_074 : scan droppedRoundTripCheck 49152 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_057 join_058

private theorem join_075 : scan droppedRoundTripCheck 57344 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_059 join_060

private theorem join_076 : scan droppedRoundTripCheck 65536 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_061 join_062

private theorem join_077 : scan droppedRoundTripCheck 73728 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_063 join_064

private theorem join_078 : scan droppedRoundTripCheck 81920 8192 = true :=
  scan_join (left := 4096) (right := 4096) join_065 join_066

private theorem join_079 : scan droppedRoundTripCheck 0 16384 = true :=
  scan_join (left := 8192) (right := 8192) join_068 join_069

private theorem join_080 : scan droppedRoundTripCheck 16384 16384 = true :=
  scan_join (left := 8192) (right := 8192) join_070 join_071

private theorem join_081 : scan droppedRoundTripCheck 32768 16384 = true :=
  scan_join (left := 8192) (right := 8192) join_072 join_073

private theorem join_082 : scan droppedRoundTripCheck 49152 16384 = true :=
  scan_join (left := 8192) (right := 8192) join_074 join_075

private theorem join_083 : scan droppedRoundTripCheck 65536 16384 = true :=
  scan_join (left := 8192) (right := 8192) join_076 join_077

private theorem join_084 : scan droppedRoundTripCheck 81920 11025 = true :=
  scan_join (left := 8192) (right := 2833) join_078 join_067

private theorem join_085 : scan droppedRoundTripCheck 0 32768 = true :=
  scan_join (left := 16384) (right := 16384) join_079 join_080

private theorem join_086 : scan droppedRoundTripCheck 32768 32768 = true :=
  scan_join (left := 16384) (right := 16384) join_081 join_082

private theorem join_087 : scan droppedRoundTripCheck 65536 27409 = true :=
  scan_join (left := 16384) (right := 11025) join_083 join_084

private theorem join_088 : scan droppedRoundTripCheck 0 65536 = true :=
  scan_join (left := 32768) (right := 32768) join_085 join_086

private theorem join_089 : scan droppedRoundTripCheck 0 92945 = true :=
  scan_join (left := 65536) (right := 27409) join_088 join_087

theorem dropped_roundtrip_all : scan droppedRoundTripCheck 0 92945 = true := join_089

#print axioms dropped_data_all
#print axioms dropped_roundtrip_all

end Elkies28.K28RetainedColumns.Checks
