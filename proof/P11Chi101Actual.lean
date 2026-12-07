import P11Assemble

set_option maxHeartbeats 0
set_option maxRecDepth 4000000
open Polynomial hiding eta
open NumberField IsDedekindDomain UniqueFactorizationMonoid
namespace Elkies28.ElevenFibreFinal.ActualCertificate
open Elkies28 Elkies28.ElevenFibreFinal Elkies28.K28KummerWitnessData
noncomputable section

def chi101_group_0_chunks : List (List (ℤ × ℕ)) :=
  (chi101_chunks.take 1)

def chi101_group_0_data : List (ℤ × ℕ) := chi101_group_0_chunks.flatten

theorem chi101_group_0_chunks_slice :
    chi101_group_0_chunks = (chi101_chunks.take 1) := rfl

def chi101_group_1_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 1).take 7)

def chi101_group_1_data : List (ℤ × ℕ) := chi101_group_1_chunks.flatten

theorem chi101_group_1_chunks_slice :
    chi101_group_1_chunks = ((chi101_chunks.drop 1).take 7) := rfl

def chi101_group_2_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 8).take 1)

def chi101_group_2_data : List (ℤ × ℕ) := chi101_group_2_chunks.flatten

theorem chi101_group_2_chunks_slice :
    chi101_group_2_chunks = ((chi101_chunks.drop 8).take 1) := rfl

def chi101_group_3_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 9).take 5)

def chi101_group_3_data : List (ℤ × ℕ) := chi101_group_3_chunks.flatten

theorem chi101_group_3_chunks_slice :
    chi101_group_3_chunks = ((chi101_chunks.drop 9).take 5) := rfl

def chi101_group_4_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 14).take 2)

def chi101_group_4_data : List (ℤ × ℕ) := chi101_group_4_chunks.flatten

theorem chi101_group_4_chunks_slice :
    chi101_group_4_chunks = ((chi101_chunks.drop 14).take 2) := rfl

def chi101_group_5_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 16).take 10)

def chi101_group_5_data : List (ℤ × ℕ) := chi101_group_5_chunks.flatten

theorem chi101_group_5_chunks_slice :
    chi101_group_5_chunks = ((chi101_chunks.drop 16).take 10) := rfl

def chi101_group_6_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 26).take 4)

def chi101_group_6_data : List (ℤ × ℕ) := chi101_group_6_chunks.flatten

theorem chi101_group_6_chunks_slice :
    chi101_group_6_chunks = ((chi101_chunks.drop 26).take 4) := rfl

def chi101_group_7_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 30).take 1)

def chi101_group_7_data : List (ℤ × ℕ) := chi101_group_7_chunks.flatten

theorem chi101_group_7_chunks_slice :
    chi101_group_7_chunks = ((chi101_chunks.drop 30).take 1) := rfl

def chi101_group_8_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 31).take 5)

def chi101_group_8_data : List (ℤ × ℕ) := chi101_group_8_chunks.flatten

theorem chi101_group_8_chunks_slice :
    chi101_group_8_chunks = ((chi101_chunks.drop 31).take 5) := rfl

def chi101_group_9_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 36).take 2)

def chi101_group_9_data : List (ℤ × ℕ) := chi101_group_9_chunks.flatten

theorem chi101_group_9_chunks_slice :
    chi101_group_9_chunks = ((chi101_chunks.drop 36).take 2) := rfl

def chi101_group_10_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 38).take 2)

def chi101_group_10_data : List (ℤ × ℕ) := chi101_group_10_chunks.flatten

theorem chi101_group_10_chunks_slice :
    chi101_group_10_chunks = ((chi101_chunks.drop 38).take 2) := rfl

def chi101_group_11_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 40).take 1)

def chi101_group_11_data : List (ℤ × ℕ) := chi101_group_11_chunks.flatten

theorem chi101_group_11_chunks_slice :
    chi101_group_11_chunks = ((chi101_chunks.drop 40).take 1) := rfl

def chi101_group_12_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 41).take 3)

def chi101_group_12_data : List (ℤ × ℕ) := chi101_group_12_chunks.flatten

theorem chi101_group_12_chunks_slice :
    chi101_group_12_chunks = ((chi101_chunks.drop 41).take 3) := rfl

def chi101_group_13_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 44).take 1)

def chi101_group_13_data : List (ℤ × ℕ) := chi101_group_13_chunks.flatten

theorem chi101_group_13_chunks_slice :
    chi101_group_13_chunks = ((chi101_chunks.drop 44).take 1) := rfl

def chi101_group_14_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 45).take 1)

def chi101_group_14_data : List (ℤ × ℕ) := chi101_group_14_chunks.flatten

theorem chi101_group_14_chunks_slice :
    chi101_group_14_chunks = ((chi101_chunks.drop 45).take 1) := rfl

def chi101_group_15_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 46).take 2)

def chi101_group_15_data : List (ℤ × ℕ) := chi101_group_15_chunks.flatten

theorem chi101_group_15_chunks_slice :
    chi101_group_15_chunks = ((chi101_chunks.drop 46).take 2) := rfl

def chi101_group_16_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 48).take 4)

def chi101_group_16_data : List (ℤ × ℕ) := chi101_group_16_chunks.flatten

theorem chi101_group_16_chunks_slice :
    chi101_group_16_chunks = ((chi101_chunks.drop 48).take 4) := rfl

def chi101_group_17_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 52).take 5)

def chi101_group_17_data : List (ℤ × ℕ) := chi101_group_17_chunks.flatten

theorem chi101_group_17_chunks_slice :
    chi101_group_17_chunks = ((chi101_chunks.drop 52).take 5) := rfl

def chi101_group_18_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 57).take 1)

def chi101_group_18_data : List (ℤ × ℕ) := chi101_group_18_chunks.flatten

theorem chi101_group_18_chunks_slice :
    chi101_group_18_chunks = ((chi101_chunks.drop 57).take 1) := rfl

def chi101_group_19_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 58).take 2)

def chi101_group_19_data : List (ℤ × ℕ) := chi101_group_19_chunks.flatten

theorem chi101_group_19_chunks_slice :
    chi101_group_19_chunks = ((chi101_chunks.drop 58).take 2) := rfl

def chi101_group_20_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 60).take 3)

def chi101_group_20_data : List (ℤ × ℕ) := chi101_group_20_chunks.flatten

theorem chi101_group_20_chunks_slice :
    chi101_group_20_chunks = ((chi101_chunks.drop 60).take 3) := rfl

def chi101_group_21_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 63).take 3)

def chi101_group_21_data : List (ℤ × ℕ) := chi101_group_21_chunks.flatten

theorem chi101_group_21_chunks_slice :
    chi101_group_21_chunks = ((chi101_chunks.drop 63).take 3) := rfl

def chi101_group_22_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 66).take 12)

def chi101_group_22_data : List (ℤ × ℕ) := chi101_group_22_chunks.flatten

theorem chi101_group_22_chunks_slice :
    chi101_group_22_chunks = ((chi101_chunks.drop 66).take 12) := rfl

def chi101_group_23_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 78).take 1)

def chi101_group_23_data : List (ℤ × ℕ) := chi101_group_23_chunks.flatten

theorem chi101_group_23_chunks_slice :
    chi101_group_23_chunks = ((chi101_chunks.drop 78).take 1) := rfl

def chi101_group_24_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 79).take 3)

def chi101_group_24_data : List (ℤ × ℕ) := chi101_group_24_chunks.flatten

theorem chi101_group_24_chunks_slice :
    chi101_group_24_chunks = ((chi101_chunks.drop 79).take 3) := rfl

def chi101_group_25_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 82).take 7)

def chi101_group_25_data : List (ℤ × ℕ) := chi101_group_25_chunks.flatten

theorem chi101_group_25_chunks_slice :
    chi101_group_25_chunks = ((chi101_chunks.drop 82).take 7) := rfl

def chi101_group_26_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 89).take 6)

def chi101_group_26_data : List (ℤ × ℕ) := chi101_group_26_chunks.flatten

theorem chi101_group_26_chunks_slice :
    chi101_group_26_chunks = ((chi101_chunks.drop 89).take 6) := rfl

def chi101_group_27_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 95).take 1)

def chi101_group_27_data : List (ℤ × ℕ) := chi101_group_27_chunks.flatten

theorem chi101_group_27_chunks_slice :
    chi101_group_27_chunks = ((chi101_chunks.drop 95).take 1) := rfl

def chi101_group_28_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 96).take 1)

def chi101_group_28_data : List (ℤ × ℕ) := chi101_group_28_chunks.flatten

theorem chi101_group_28_chunks_slice :
    chi101_group_28_chunks = ((chi101_chunks.drop 96).take 1) := rfl

def chi101_group_29_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 97).take 1)

def chi101_group_29_data : List (ℤ × ℕ) := chi101_group_29_chunks.flatten

theorem chi101_group_29_chunks_slice :
    chi101_group_29_chunks = ((chi101_chunks.drop 97).take 1) := rfl

def chi101_group_30_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 98).take 5)

def chi101_group_30_data : List (ℤ × ℕ) := chi101_group_30_chunks.flatten

theorem chi101_group_30_chunks_slice :
    chi101_group_30_chunks = ((chi101_chunks.drop 98).take 5) := rfl

def chi101_group_31_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 103).take 2)

def chi101_group_31_data : List (ℤ × ℕ) := chi101_group_31_chunks.flatten

theorem chi101_group_31_chunks_slice :
    chi101_group_31_chunks = ((chi101_chunks.drop 103).take 2) := rfl

def chi101_group_32_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 105).take 8)

def chi101_group_32_data : List (ℤ × ℕ) := chi101_group_32_chunks.flatten

theorem chi101_group_32_chunks_slice :
    chi101_group_32_chunks = ((chi101_chunks.drop 105).take 8) := rfl

def chi101_group_33_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 113).take 3)

def chi101_group_33_data : List (ℤ × ℕ) := chi101_group_33_chunks.flatten

theorem chi101_group_33_chunks_slice :
    chi101_group_33_chunks = ((chi101_chunks.drop 113).take 3) := rfl

def chi101_group_34_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 116).take 2)

def chi101_group_34_data : List (ℤ × ℕ) := chi101_group_34_chunks.flatten

theorem chi101_group_34_chunks_slice :
    chi101_group_34_chunks = ((chi101_chunks.drop 116).take 2) := rfl

def chi101_group_35_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 118).take 1)

def chi101_group_35_data : List (ℤ × ℕ) := chi101_group_35_chunks.flatten

theorem chi101_group_35_chunks_slice :
    chi101_group_35_chunks = ((chi101_chunks.drop 118).take 1) := rfl

def chi101_group_36_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 119).take 4)

def chi101_group_36_data : List (ℤ × ℕ) := chi101_group_36_chunks.flatten

theorem chi101_group_36_chunks_slice :
    chi101_group_36_chunks = ((chi101_chunks.drop 119).take 4) := rfl

def chi101_group_37_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 123).take 7)

def chi101_group_37_data : List (ℤ × ℕ) := chi101_group_37_chunks.flatten

theorem chi101_group_37_chunks_slice :
    chi101_group_37_chunks = ((chi101_chunks.drop 123).take 7) := rfl

def chi101_group_38_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 130).take 3)

def chi101_group_38_data : List (ℤ × ℕ) := chi101_group_38_chunks.flatten

theorem chi101_group_38_chunks_slice :
    chi101_group_38_chunks = ((chi101_chunks.drop 130).take 3) := rfl

def chi101_group_39_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 133).take 1)

def chi101_group_39_data : List (ℤ × ℕ) := chi101_group_39_chunks.flatten

theorem chi101_group_39_chunks_slice :
    chi101_group_39_chunks = ((chi101_chunks.drop 133).take 1) := rfl

def chi101_group_40_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 134).take 2)

def chi101_group_40_data : List (ℤ × ℕ) := chi101_group_40_chunks.flatten

theorem chi101_group_40_chunks_slice :
    chi101_group_40_chunks = ((chi101_chunks.drop 134).take 2) := rfl

def chi101_group_41_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 136).take 3)

def chi101_group_41_data : List (ℤ × ℕ) := chi101_group_41_chunks.flatten

theorem chi101_group_41_chunks_slice :
    chi101_group_41_chunks = ((chi101_chunks.drop 136).take 3) := rfl

def chi101_group_42_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 139).take 8)

def chi101_group_42_data : List (ℤ × ℕ) := chi101_group_42_chunks.flatten

theorem chi101_group_42_chunks_slice :
    chi101_group_42_chunks = ((chi101_chunks.drop 139).take 8) := rfl

def chi101_group_43_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 147).take 1)

def chi101_group_43_data : List (ℤ × ℕ) := chi101_group_43_chunks.flatten

theorem chi101_group_43_chunks_slice :
    chi101_group_43_chunks = ((chi101_chunks.drop 147).take 1) := rfl

def chi101_group_44_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 148).take 3)

def chi101_group_44_data : List (ℤ × ℕ) := chi101_group_44_chunks.flatten

theorem chi101_group_44_chunks_slice :
    chi101_group_44_chunks = ((chi101_chunks.drop 148).take 3) := rfl

def chi101_group_45_chunks : List (List (ℤ × ℕ)) :=
  ((chi101_chunks.drop 151).take 7)

def chi101_group_45_data : List (ℤ × ℕ) := chi101_group_45_chunks.flatten

theorem chi101_group_45_chunks_slice :
    chi101_group_45_chunks = ((chi101_chunks.drop 151).take 7) := rfl

def chi101_group_chunks : List (List (List (ℤ × ℕ))) :=
  [chi101_group_0_chunks,
   chi101_group_1_chunks,
   chi101_group_2_chunks,
   chi101_group_3_chunks,
   chi101_group_4_chunks,
   chi101_group_5_chunks,
   chi101_group_6_chunks,
   chi101_group_7_chunks,
   chi101_group_8_chunks,
   chi101_group_9_chunks,
   chi101_group_10_chunks,
   chi101_group_11_chunks,
   chi101_group_12_chunks,
   chi101_group_13_chunks,
   chi101_group_14_chunks,
   chi101_group_15_chunks,
   chi101_group_16_chunks,
   chi101_group_17_chunks,
   chi101_group_18_chunks,
   chi101_group_19_chunks,
   chi101_group_20_chunks,
   chi101_group_21_chunks,
   chi101_group_22_chunks,
   chi101_group_23_chunks,
   chi101_group_24_chunks,
   chi101_group_25_chunks,
   chi101_group_26_chunks,
   chi101_group_27_chunks,
   chi101_group_28_chunks,
   chi101_group_29_chunks,
   chi101_group_30_chunks,
   chi101_group_31_chunks,
   chi101_group_32_chunks,
   chi101_group_33_chunks,
   chi101_group_34_chunks,
   chi101_group_35_chunks,
   chi101_group_36_chunks,
   chi101_group_37_chunks,
   chi101_group_38_chunks,
   chi101_group_39_chunks,
   chi101_group_40_chunks,
   chi101_group_41_chunks,
   chi101_group_42_chunks,
   chi101_group_43_chunks,
   chi101_group_44_chunks,
   chi101_group_45_chunks]


theorem chi101_group_0_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_0_data))) :=
  square_original_one chi101_group_0_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_0_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_0_data))) :=
  square_original_two chi101_group_0_data 128 (2,2) (8,1) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_1_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_1_data))) :=
  square_original_one chi101_group_1_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_1_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_1_data))) :=
  square_original_two chi101_group_1_data 896 (5,6) (2,9) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_2_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_2_data))) :=
  square_original_one chi101_group_2_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_2_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_2_data))) :=
  square_original_two chi101_group_2_data 128 (3,6) (10,7) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_3_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_3_data))) :=
  square_original_one chi101_group_3_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_3_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_3_data))) :=
  square_original_two chi101_group_3_data 640 (1,9) (6,7) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_4_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_4_data))) :=
  square_original_one chi101_group_4_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_4_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_4_data))) :=
  square_original_two chi101_group_4_data 256 (2,0) (6,0) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_5_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_5_data))) :=
  square_original_one chi101_group_5_data 2 6 (by decide) (by decide) (by decide)

theorem chi101_group_5_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_5_data))) :=
  square_original_two chi101_group_5_data 1280 (3,1) (10,9) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_6_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_6_data))) :=
  square_original_one chi101_group_6_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_6_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_6_data))) :=
  square_original_two chi101_group_6_data 512 (3,7) (1,8) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_7_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_7_data))) :=
  square_original_one chi101_group_7_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_7_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_7_data))) :=
  square_original_two chi101_group_7_data 128 (1,5) (0,1) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_8_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_8_data))) :=
  square_original_one chi101_group_8_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_8_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_8_data))) :=
  square_original_two chi101_group_8_data 640 (3,2) (1,6) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_9_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_9_data))) :=
  square_original_one chi101_group_9_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_9_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_9_data))) :=
  square_original_two chi101_group_9_data 256 (3,5) (2,6) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_10_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_10_data))) :=
  square_original_one chi101_group_10_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_10_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_10_data))) :=
  square_original_two chi101_group_10_data 256 (1,0) (1,0) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_11_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_11_data))) :=
  square_original_one chi101_group_11_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_11_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_11_data))) :=
  square_original_two chi101_group_11_data 128 (2,0) (6,0) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_12_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_12_data))) :=
  square_original_one chi101_group_12_data 2 6 (by decide) (by decide) (by decide)

theorem chi101_group_12_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_12_data))) :=
  square_original_two chi101_group_12_data 384 (3,10) (9,9) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_13_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_13_data))) :=
  square_original_one chi101_group_13_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_13_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_13_data))) :=
  square_original_two chi101_group_13_data 128 (5,7) (5,8) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_14_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_14_data))) :=
  square_original_one chi101_group_14_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_14_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_14_data))) :=
  square_original_two chi101_group_14_data 128 (1,9) (6,7) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_15_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_15_data))) :=
  square_original_one chi101_group_15_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_15_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_15_data))) :=
  square_original_two chi101_group_15_data 256 (2,8) (4,8) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_16_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_16_data))) :=
  square_original_one chi101_group_16_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_16_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_16_data))) :=
  square_original_two chi101_group_16_data 512 (4,0) (3,0) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_17_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_17_data))) :=
  square_original_one chi101_group_17_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_17_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_17_data))) :=
  square_original_two chi101_group_17_data 640 (4,8) (2,8) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_18_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_18_data))) :=
  square_original_one chi101_group_18_data 5 9 (by decide) (by decide) (by decide)

theorem chi101_group_18_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_18_data))) :=
  square_original_two chi101_group_18_data 128 (4,9) (0,3) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_19_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_19_data))) :=
  square_original_one chi101_group_19_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_19_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_19_data))) :=
  square_original_two chi101_group_19_data 256 (1,6) (3,2) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_20_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_20_data))) :=
  square_original_one chi101_group_20_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_20_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_20_data))) :=
  square_original_two chi101_group_20_data 384 (1,5) (0,1) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_21_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_21_data))) :=
  square_original_one chi101_group_21_data 2 6 (by decide) (by decide) (by decide)

theorem chi101_group_21_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_21_data))) :=
  square_original_two chi101_group_21_data 384 (2,4) (4,5) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_22_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_22_data))) :=
  square_original_one chi101_group_22_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_22_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_22_data))) :=
  square_original_two chi101_group_22_data 1536 (0,2) (6,8) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_23_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_23_data))) :=
  square_original_one chi101_group_23_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_23_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_23_data))) :=
  square_original_two chi101_group_23_data 128 (5,4) (10,2) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_24_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_24_data))) :=
  square_original_one chi101_group_24_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_24_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_24_data))) :=
  square_original_two chi101_group_24_data 384 (5,1) (10,8) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_25_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_25_data))) :=
  square_original_one chi101_group_25_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_25_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_25_data))) :=
  square_original_two chi101_group_25_data 896 (2,5) (7,9) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_26_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_26_data))) :=
  square_original_one chi101_group_26_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_26_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_26_data))) :=
  square_original_two chi101_group_26_data 768 (1,8) (3,7) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_27_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_27_data))) :=
  square_original_one chi101_group_27_data 2 6 (by decide) (by decide) (by decide)

theorem chi101_group_27_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_27_data))) :=
  square_original_two chi101_group_27_data 128 (5,8) (5,7) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_28_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_28_data))) :=
  square_original_one chi101_group_28_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_28_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_28_data))) :=
  square_original_two chi101_group_28_data 128 (5,4) (10,2) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_29_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_29_data))) :=
  square_original_one chi101_group_29_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_29_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_29_data))) :=
  square_original_two chi101_group_29_data 128 (2,2) (8,1) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_30_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_30_data))) :=
  square_original_one chi101_group_30_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_30_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_30_data))) :=
  square_original_two chi101_group_30_data 640 (4,8) (2,8) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_31_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_31_data))) :=
  square_original_one chi101_group_31_data 2 6 (by decide) (by decide) (by decide)

theorem chi101_group_31_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_31_data))) :=
  square_original_two chi101_group_31_data 256 (5,0) (9,0) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_32_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_32_data))) :=
  square_original_one chi101_group_32_data 5 9 (by decide) (by decide) (by decide)

theorem chi101_group_32_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_32_data))) :=
  square_original_two chi101_group_32_data 1024 (4,5) (2,4) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_33_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_33_data))) :=
  square_original_one chi101_group_33_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_33_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_33_data))) :=
  square_original_two chi101_group_33_data 384 (3,0) (4,0) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_34_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_34_data))) :=
  square_original_one chi101_group_34_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_34_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_34_data))) :=
  square_original_two chi101_group_34_data 256 (2,5) (7,9) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_35_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_35_data))) :=
  square_original_one chi101_group_35_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_35_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_35_data))) :=
  square_original_two chi101_group_35_data 128 (1,7) (5,5) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_36_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_36_data))) :=
  square_original_one chi101_group_36_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_36_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_36_data))) :=
  square_original_two chi101_group_36_data 512 (5,5) (1,7) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_37_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_37_data))) :=
  square_original_one chi101_group_37_data 5 9 (by decide) (by decide) (by decide)

theorem chi101_group_37_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_37_data))) :=
  square_original_two chi101_group_37_data 896 (5,3) (0,9) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_38_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_38_data))) :=
  square_original_one chi101_group_38_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_38_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_38_data))) :=
  square_original_two chi101_group_38_data 384 (1,7) (5,5) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_39_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_39_data))) :=
  square_original_one chi101_group_39_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_39_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_39_data))) :=
  square_original_two chi101_group_39_data 128 (2,10) (0,6) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_40_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_40_data))) :=
  square_original_one chi101_group_40_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_40_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_40_data))) :=
  square_original_two chi101_group_40_data 256 (3,2) (1,6) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_41_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_41_data))) :=
  square_original_one chi101_group_41_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_41_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_41_data))) :=
  square_original_two chi101_group_41_data 384 (3,4) (0,4) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_42_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_42_data))) :=
  square_original_one chi101_group_42_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_42_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_42_data))) :=
  square_original_two chi101_group_42_data 1024 (4,6) (4,4) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_43_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_43_data))) :=
  square_original_one chi101_group_43_data 1 1 (by decide) (by decide) (by decide)

theorem chi101_group_43_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_43_data))) :=
  square_original_two chi101_group_43_data 128 (5,10) (6,2) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_44_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_44_data))) :=
  square_original_one chi101_group_44_data 3 4 (by decide) (by decide) (by decide)

theorem chi101_group_44_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_44_data))) :=
  square_original_two chi101_group_44_data 384 (3,8) (7,4) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_45_one : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_45_data))) :=
  square_original_one chi101_group_45_data 4 3 (by decide) (by decide) (by decide)

theorem chi101_group_45_two : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct chi101_group_45_data))) :=
  square_original_two chi101_group_45_data 773 (2,1) (7,1) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem chi101_group_chunks_eq : chi101_group_chunks.flatten = chi101_chunks := rfl


theorem chi101_group_one_glue : ∀ g ∈ chi101_group_chunks,
    IsSquare (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct g.flatten))) := by
  rw [show chi101_group_chunks = [
    chi101_group_0_chunks,
    chi101_group_1_chunks,
    chi101_group_2_chunks,
    chi101_group_3_chunks,
    chi101_group_4_chunks,
    chi101_group_5_chunks,
    chi101_group_6_chunks,
    chi101_group_7_chunks,
    chi101_group_8_chunks,
    chi101_group_9_chunks,
    chi101_group_10_chunks,
    chi101_group_11_chunks,
    chi101_group_12_chunks,
    chi101_group_13_chunks,
    chi101_group_14_chunks,
    chi101_group_15_chunks,
    chi101_group_16_chunks,
    chi101_group_17_chunks,
    chi101_group_18_chunks,
    chi101_group_19_chunks,
    chi101_group_20_chunks,
    chi101_group_21_chunks,
    chi101_group_22_chunks,
    chi101_group_23_chunks,
    chi101_group_24_chunks,
    chi101_group_25_chunks,
    chi101_group_26_chunks,
    chi101_group_27_chunks,
    chi101_group_28_chunks,
    chi101_group_29_chunks,
    chi101_group_30_chunks,
    chi101_group_31_chunks,
    chi101_group_32_chunks,
    chi101_group_33_chunks,
    chi101_group_34_chunks,
    chi101_group_35_chunks,
    chi101_group_36_chunks,
    chi101_group_37_chunks,
    chi101_group_38_chunks,
    chi101_group_39_chunks,
    chi101_group_40_chunks,
    chi101_group_41_chunks,
    chi101_group_42_chunks,
    chi101_group_43_chunks,
    chi101_group_44_chunks,
    chi101_group_45_chunks] from rfl]
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chi101_group_0_one
  · exact chi101_group_1_one
  · exact chi101_group_2_one
  · exact chi101_group_3_one
  · exact chi101_group_4_one
  · exact chi101_group_5_one
  · exact chi101_group_6_one
  · exact chi101_group_7_one
  · exact chi101_group_8_one
  · exact chi101_group_9_one
  · exact chi101_group_10_one
  · exact chi101_group_11_one
  · exact chi101_group_12_one
  · exact chi101_group_13_one
  · exact chi101_group_14_one
  · exact chi101_group_15_one
  · exact chi101_group_16_one
  · exact chi101_group_17_one
  · exact chi101_group_18_one
  · exact chi101_group_19_one
  · exact chi101_group_20_one
  · exact chi101_group_21_one
  · exact chi101_group_22_one
  · exact chi101_group_23_one
  · exact chi101_group_24_one
  · exact chi101_group_25_one
  · exact chi101_group_26_one
  · exact chi101_group_27_one
  · exact chi101_group_28_one
  · exact chi101_group_29_one
  · exact chi101_group_30_one
  · exact chi101_group_31_one
  · exact chi101_group_32_one
  · exact chi101_group_33_one
  · exact chi101_group_34_one
  · exact chi101_group_35_one
  · exact chi101_group_36_one
  · exact chi101_group_37_one
  · exact chi101_group_38_one
  · exact chi101_group_39_one
  · exact chi101_group_40_one
  · exact chi101_group_41_one
  · exact chi101_group_42_one
  · exact chi101_group_43_one
  · exact chi101_group_44_one
  · exact chi101_group_45_one

theorem chi101_at_vOne : IsSquare
    (algebraMap K28Cubic.K (New.LocField vOne)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (chi101_integral))) := by
  simpa only [chi101_integral,chi101_data,chi101_group_chunks_eq] using
    (square_groups vOne chi101_group_chunks chi101_group_one_glue)


theorem chi101_group_two_glue : ∀ g ∈ chi101_group_chunks,
    IsSquare (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (integralProduct g.flatten))) := by
  rw [show chi101_group_chunks = [
    chi101_group_0_chunks,
    chi101_group_1_chunks,
    chi101_group_2_chunks,
    chi101_group_3_chunks,
    chi101_group_4_chunks,
    chi101_group_5_chunks,
    chi101_group_6_chunks,
    chi101_group_7_chunks,
    chi101_group_8_chunks,
    chi101_group_9_chunks,
    chi101_group_10_chunks,
    chi101_group_11_chunks,
    chi101_group_12_chunks,
    chi101_group_13_chunks,
    chi101_group_14_chunks,
    chi101_group_15_chunks,
    chi101_group_16_chunks,
    chi101_group_17_chunks,
    chi101_group_18_chunks,
    chi101_group_19_chunks,
    chi101_group_20_chunks,
    chi101_group_21_chunks,
    chi101_group_22_chunks,
    chi101_group_23_chunks,
    chi101_group_24_chunks,
    chi101_group_25_chunks,
    chi101_group_26_chunks,
    chi101_group_27_chunks,
    chi101_group_28_chunks,
    chi101_group_29_chunks,
    chi101_group_30_chunks,
    chi101_group_31_chunks,
    chi101_group_32_chunks,
    chi101_group_33_chunks,
    chi101_group_34_chunks,
    chi101_group_35_chunks,
    chi101_group_36_chunks,
    chi101_group_37_chunks,
    chi101_group_38_chunks,
    chi101_group_39_chunks,
    chi101_group_40_chunks,
    chi101_group_41_chunks,
    chi101_group_42_chunks,
    chi101_group_43_chunks,
    chi101_group_44_chunks,
    chi101_group_45_chunks] from rfl]
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chi101_group_0_two
  · exact chi101_group_1_two
  · exact chi101_group_2_two
  · exact chi101_group_3_two
  · exact chi101_group_4_two
  · exact chi101_group_5_two
  · exact chi101_group_6_two
  · exact chi101_group_7_two
  · exact chi101_group_8_two
  · exact chi101_group_9_two
  · exact chi101_group_10_two
  · exact chi101_group_11_two
  · exact chi101_group_12_two
  · exact chi101_group_13_two
  · exact chi101_group_14_two
  · exact chi101_group_15_two
  · exact chi101_group_16_two
  · exact chi101_group_17_two
  · exact chi101_group_18_two
  · exact chi101_group_19_two
  · exact chi101_group_20_two
  · exact chi101_group_21_two
  · exact chi101_group_22_two
  · exact chi101_group_23_two
  · exact chi101_group_24_two
  · exact chi101_group_25_two
  · exact chi101_group_26_two
  · exact chi101_group_27_two
  · exact chi101_group_28_two
  · exact chi101_group_29_two
  · exact chi101_group_30_two
  · exact chi101_group_31_two
  · exact chi101_group_32_two
  · exact chi101_group_33_two
  · exact chi101_group_34_two
  · exact chi101_group_35_two
  · exact chi101_group_36_two
  · exact chi101_group_37_two
  · exact chi101_group_38_two
  · exact chi101_group_39_two
  · exact chi101_group_40_two
  · exact chi101_group_41_two
  · exact chi101_group_42_two
  · exact chi101_group_43_two
  · exact chi101_group_44_two
  · exact chi101_group_45_two

theorem chi101_at_vTwo : IsSquare
    (algebraMap K28Cubic.K (New.LocField vTwo)
      (algebraMap (𝓞 K28Cubic.K) K28Cubic.K (chi101_integral))) := by
  simpa only [chi101_integral,chi101_data,chi101_group_chunks_eq] using
    (square_groups vTwo chi101_group_chunks chi101_group_two_glue)

#print sig chi101_at_vOne
#print axioms chi101_at_vOne

#print sig chi101_at_vTwo
#print axioms chi101_at_vTwo
end
end Elkies28.ElevenFibreFinal.ActualCertificate
