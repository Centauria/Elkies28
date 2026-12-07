import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z008
import roots.K28Z009

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G094
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem279 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C279.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))

private lemma mem280 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C280.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

private lemma mem281 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C281.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem282 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C282.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row142948
local instance : Fact (Nat.Prime 693739) := ⟨Elkies28.K28Z008.datum472.prime⟩
noncomputable def split : SplitData 693739 where
  t0 := Elkies28.K28Z008.datum472.translatedRoot
  t1 := Elkies28.K28Z008.datum473.translatedRoot
  t2 := Elkies28.K28Z008.datum474.translatedRoot
  exponent := Elkies28.K28Z008.datum472.exponent
  root0 := Elkies28.K28Z008.datum472.root
  root1 := Elkies28.K28Z008.datum473.root
  root2 := Elkies28.K28Z008.datum474.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55889, by decide⟩ ⟨55890, by decide⟩ ⟨55891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142948) = [(55889, 2), (55890, 2), (55891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum472 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum473 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum474 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum472 (mem279 Elkies28.K28Z008.datum472 hm0) ⟨55889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum473 (mem279 Elkies28.K28Z008.datum473 hm1) ⟨55890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum474 (mem279 Elkies28.K28Z008.datum474 hm2) ⟨55891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142948

namespace Row142949
local instance : Fact (Nat.Prime 693743) := ⟨Elkies28.K28Z008.datum475.prime⟩
noncomputable def split : SplitData 693743 where
  t0 := Elkies28.K28Z008.datum475.translatedRoot
  t1 := Elkies28.K28Z008.datum476.translatedRoot
  t2 := Elkies28.K28Z008.datum477.translatedRoot
  exponent := Elkies28.K28Z008.datum475.exponent
  root0 := Elkies28.K28Z008.datum475.root
  root1 := Elkies28.K28Z008.datum476.root
  root2 := Elkies28.K28Z008.datum477.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55892, by decide⟩ ⟨55893, by decide⟩ ⟨55894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142949) = [(55892, 2), (55893, 2), (55894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum475 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum476 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum477 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum475 (mem279 Elkies28.K28Z008.datum475 hm0) ⟨55892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum476 (mem279 Elkies28.K28Z008.datum476 hm1) ⟨55893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum477 (mem279 Elkies28.K28Z008.datum477 hm2) ⟨55894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142949

namespace Row142950
local instance : Fact (Nat.Prime 693877) := ⟨Elkies28.K28Z008.datum485.prime⟩
noncomputable def split : SplitData 693877 where
  t0 := Elkies28.K28Z008.datum485.translatedRoot
  t1 := Elkies28.K28Z008.datum486.translatedRoot
  t2 := Elkies28.K28Z008.datum487.translatedRoot
  exponent := Elkies28.K28Z008.datum485.exponent
  root0 := Elkies28.K28Z008.datum485.root
  root1 := Elkies28.K28Z008.datum486.root
  root2 := Elkies28.K28Z008.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55902, by decide⟩ ⟨55903, by decide⟩ ⟨55904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142950) = [(55902, 2), (55903, 2), (55904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum485 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum486 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum487 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum485 (mem279 Elkies28.K28Z008.datum485 hm0) ⟨55902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum486 (mem279 Elkies28.K28Z008.datum486 hm1) ⟨55903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum487 (mem279 Elkies28.K28Z008.datum487 hm2) ⟨55904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142950

namespace Row142951
local instance : Fact (Nat.Prime 693881) := ⟨Elkies28.K28Z008.datum488.prime⟩
noncomputable def split : SplitData 693881 where
  t0 := Elkies28.K28Z008.datum488.translatedRoot
  t1 := Elkies28.K28Z008.datum489.translatedRoot
  t2 := Elkies28.K28Z008.datum490.translatedRoot
  exponent := Elkies28.K28Z008.datum488.exponent
  root0 := Elkies28.K28Z008.datum488.root
  root1 := Elkies28.K28Z008.datum489.root
  root2 := Elkies28.K28Z008.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55905, by decide⟩ ⟨55906, by decide⟩ ⟨55907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142951) = [(55905, 2), (55906, 2), (55907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum488 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum489 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum490 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum488 (mem279 Elkies28.K28Z008.datum488 hm0) ⟨55905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum489 (mem279 Elkies28.K28Z008.datum489 hm1) ⟨55906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum490 (mem279 Elkies28.K28Z008.datum490 hm2) ⟨55907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142951

namespace Row142952
local instance : Fact (Nat.Prime 694069) := ⟨Elkies28.K28Z008.datum496.prime⟩
noncomputable def split : SplitData 694069 where
  t0 := Elkies28.K28Z008.datum496.translatedRoot
  t1 := Elkies28.K28Z008.datum497.translatedRoot
  t2 := Elkies28.K28Z008.datum498.translatedRoot
  exponent := Elkies28.K28Z008.datum496.exponent
  root0 := Elkies28.K28Z008.datum496.root
  root1 := Elkies28.K28Z008.datum497.root
  root2 := Elkies28.K28Z008.datum498.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55913, by decide⟩ ⟨55914, by decide⟩ ⟨55915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142952) = [(55913, 2), (55914, 2), (55915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum496 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum497 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum498 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum496 (mem279 Elkies28.K28Z008.datum496 hm0) ⟨55913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum497 (mem279 Elkies28.K28Z008.datum497 hm1) ⟨55914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum498 (mem279 Elkies28.K28Z008.datum498 hm2) ⟨55915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142952

namespace Row142953
local instance : Fact (Nat.Prime 694081) := ⟨Elkies28.K28Z008.datum500.prime⟩
noncomputable def split : SplitData 694081 where
  t0 := Elkies28.K28Z008.datum500.translatedRoot
  t1 := Elkies28.K28Z008.datum501.translatedRoot
  t2 := Elkies28.K28Z008.datum502.translatedRoot
  exponent := Elkies28.K28Z008.datum500.exponent
  root0 := Elkies28.K28Z008.datum500.root
  root1 := Elkies28.K28Z008.datum501.root
  root2 := Elkies28.K28Z008.datum502.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55917, by decide⟩ ⟨55918, by decide⟩ ⟨55919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142953) = [(55917, 2), (55918, 2), (55919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum500 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum501 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum502 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum500 (mem279 Elkies28.K28Z008.datum500 hm0) ⟨55917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum501 (mem279 Elkies28.K28Z008.datum501 hm1) ⟨55918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum502 (mem279 Elkies28.K28Z008.datum502 hm2) ⟨55919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142953

namespace Row142954
local instance : Fact (Nat.Prime 694189) := ⟨Elkies28.K28Z008.datum506.prime⟩
noncomputable def split : SplitData 694189 where
  t0 := Elkies28.K28Z008.datum506.translatedRoot
  t1 := Elkies28.K28Z008.datum507.translatedRoot
  t2 := Elkies28.K28Z008.datum508.translatedRoot
  exponent := Elkies28.K28Z008.datum506.exponent
  root0 := Elkies28.K28Z008.datum506.root
  root1 := Elkies28.K28Z008.datum507.root
  root2 := Elkies28.K28Z008.datum508.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55923, by decide⟩ ⟨55924, by decide⟩ ⟨55925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142954) = [(55923, 2), (55924, 2), (55925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum506 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum507 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum508 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum506 (mem279 Elkies28.K28Z008.datum506 hm0) ⟨55923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum507 (mem279 Elkies28.K28Z008.datum507 hm1) ⟨55924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum508 (mem279 Elkies28.K28Z008.datum508 hm2) ⟨55925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142954

namespace Row142955
local instance : Fact (Nat.Prime 694193) := ⟨Elkies28.K28Z008.datum509.prime⟩
noncomputable def split : SplitData 694193 where
  t0 := Elkies28.K28Z008.datum509.translatedRoot
  t1 := Elkies28.K28Z008.datum510.translatedRoot
  t2 := Elkies28.K28Z008.datum511.translatedRoot
  exponent := Elkies28.K28Z008.datum509.exponent
  root0 := Elkies28.K28Z008.datum509.root
  root1 := Elkies28.K28Z008.datum510.root
  root2 := Elkies28.K28Z008.datum511.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55926, by decide⟩ ⟨55927, by decide⟩ ⟨55928, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142955) = [(55926, 2), (55927, 2), (55928, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum509 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum510 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum511 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum509 (mem279 Elkies28.K28Z008.datum509 hm0) ⟨55926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum510 (mem279 Elkies28.K28Z008.datum510 hm1) ⟨55927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum511 (mem279 Elkies28.K28Z008.datum511 hm2) ⟨55928, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142955

namespace Row142956
local instance : Fact (Nat.Prime 694201) := ⟨Elkies28.K28Z008.datum512.prime⟩
noncomputable def split : SplitData 694201 where
  t0 := Elkies28.K28Z008.datum512.translatedRoot
  t1 := Elkies28.K28Z008.datum513.translatedRoot
  t2 := Elkies28.K28Z008.datum514.translatedRoot
  exponent := Elkies28.K28Z008.datum512.exponent
  root0 := Elkies28.K28Z008.datum512.root
  root1 := Elkies28.K28Z008.datum513.root
  root2 := Elkies28.K28Z008.datum514.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55929, by decide⟩ ⟨55930, by decide⟩ ⟨55931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142956) = [(55929, 2), (55930, 2), (55931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum512 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum513 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum514 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum512 (mem279 Elkies28.K28Z008.datum512 hm0) ⟨55929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum513 (mem279 Elkies28.K28Z008.datum513 hm1) ⟨55930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum514 (mem279 Elkies28.K28Z008.datum514 hm2) ⟨55931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142956

namespace Row142957
local instance : Fact (Nat.Prime 694223) := ⟨Elkies28.K28Z008.datum516.prime⟩
noncomputable def split : SplitData 694223 where
  t0 := Elkies28.K28Z008.datum516.translatedRoot
  t1 := Elkies28.K28Z008.datum517.translatedRoot
  t2 := Elkies28.K28Z008.datum518.translatedRoot
  exponent := Elkies28.K28Z008.datum516.exponent
  root0 := Elkies28.K28Z008.datum516.root
  root1 := Elkies28.K28Z008.datum517.root
  root2 := Elkies28.K28Z008.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55933, by decide⟩ ⟨55934, by decide⟩ ⟨55935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142957) = [(55933, 2), (55934, 2), (55935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum516 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum517 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum518 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum516 (mem279 Elkies28.K28Z008.datum516 hm0) ⟨55933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum517 (mem279 Elkies28.K28Z008.datum517 hm1) ⟨55934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum518 (mem279 Elkies28.K28Z008.datum518 hm2) ⟨55935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142957

namespace Row142958
local instance : Fact (Nat.Prime 694319) := ⟨Elkies28.K28Z008.datum523.prime⟩
noncomputable def split : SplitData 694319 where
  t0 := Elkies28.K28Z008.datum523.translatedRoot
  t1 := Elkies28.K28Z008.datum524.translatedRoot
  t2 := Elkies28.K28Z008.datum525.translatedRoot
  exponent := Elkies28.K28Z008.datum523.exponent
  root0 := Elkies28.K28Z008.datum523.root
  root1 := Elkies28.K28Z008.datum524.root
  root2 := Elkies28.K28Z008.datum525.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55940, by decide⟩ ⟨55941, by decide⟩ ⟨55942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142958) = [(55940, 2), (55941, 2), (55942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum523 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum524 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum525 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum523 (mem279 Elkies28.K28Z008.datum523 hm0) ⟨55940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum524 (mem279 Elkies28.K28Z008.datum524 hm1) ⟨55941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum525 (mem279 Elkies28.K28Z008.datum525 hm2) ⟨55942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142958

namespace Row142959
local instance : Fact (Nat.Prime 694367) := ⟨Elkies28.K28Z008.datum529.prime⟩
noncomputable def split : SplitData 694367 where
  t0 := Elkies28.K28Z008.datum529.translatedRoot
  t1 := Elkies28.K28Z008.datum530.translatedRoot
  t2 := Elkies28.K28Z008.datum531.translatedRoot
  exponent := Elkies28.K28Z008.datum529.exponent
  root0 := Elkies28.K28Z008.datum529.root
  root1 := Elkies28.K28Z008.datum530.root
  root2 := Elkies28.K28Z008.datum531.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55946, by decide⟩ ⟨55947, by decide⟩ ⟨55948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142959) = [(55946, 2), (55947, 2), (55948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum529 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum530 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum531 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum529 (mem279 Elkies28.K28Z008.datum529 hm0) ⟨55946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum530 (mem279 Elkies28.K28Z008.datum530 hm1) ⟨55947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum531 (mem279 Elkies28.K28Z008.datum531 hm2) ⟨55948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142959

namespace Row142960
local instance : Fact (Nat.Prime 694373) := ⟨Elkies28.K28Z008.datum532.prime⟩
noncomputable def split : SplitData 694373 where
  t0 := Elkies28.K28Z008.datum532.translatedRoot
  t1 := Elkies28.K28Z008.datum533.translatedRoot
  t2 := Elkies28.K28Z008.datum534.translatedRoot
  exponent := Elkies28.K28Z008.datum532.exponent
  root0 := Elkies28.K28Z008.datum532.root
  root1 := Elkies28.K28Z008.datum533.root
  root2 := Elkies28.K28Z008.datum534.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55949, by decide⟩ ⟨55950, by decide⟩ ⟨55951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142960) = [(55949, 2), (55950, 2), (55951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum532 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum533 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum534 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum532 (mem279 Elkies28.K28Z008.datum532 hm0) ⟨55949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum533 (mem279 Elkies28.K28Z008.datum533 hm1) ⟨55950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum534 (mem279 Elkies28.K28Z008.datum534 hm2) ⟨55951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142960

namespace Row142961
local instance : Fact (Nat.Prime 694381) := ⟨Elkies28.K28Z008.datum535.prime⟩
noncomputable def split : SplitData 694381 where
  t0 := Elkies28.K28Z008.datum535.translatedRoot
  t1 := Elkies28.K28Z008.datum536.translatedRoot
  t2 := Elkies28.K28Z008.datum537.translatedRoot
  exponent := Elkies28.K28Z008.datum535.exponent
  root0 := Elkies28.K28Z008.datum535.root
  root1 := Elkies28.K28Z008.datum536.root
  root2 := Elkies28.K28Z008.datum537.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55952, by decide⟩ ⟨55953, by decide⟩ ⟨55954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142961) = [(55952, 2), (55953, 2), (55954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum535 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum536 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum537 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum535 (mem279 Elkies28.K28Z008.datum535 hm0) ⟨55952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum536 (mem279 Elkies28.K28Z008.datum536 hm1) ⟨55953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum537 (mem279 Elkies28.K28Z008.datum537 hm2) ⟨55954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142961

namespace Row142962
local instance : Fact (Nat.Prime 694483) := ⟨Elkies28.K28Z008.datum543.prime⟩
noncomputable def split : SplitData 694483 where
  t0 := Elkies28.K28Z008.datum543.translatedRoot
  t1 := Elkies28.K28Z008.datum544.translatedRoot
  t2 := Elkies28.K28Z008.datum545.translatedRoot
  exponent := Elkies28.K28Z008.datum543.exponent
  root0 := Elkies28.K28Z008.datum543.root
  root1 := Elkies28.K28Z008.datum544.root
  root2 := Elkies28.K28Z008.datum545.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55960, by decide⟩ ⟨55961, by decide⟩ ⟨55962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142962) = [(55960, 2), (55961, 2), (55962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum543 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum544 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum545 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum543 (mem279 Elkies28.K28Z008.datum543 hm0) ⟨55960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum544 (mem279 Elkies28.K28Z008.datum544 hm1) ⟨55961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum545 (mem279 Elkies28.K28Z008.datum545 hm2) ⟨55962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142962

namespace Row142963
local instance : Fact (Nat.Prime 694487) := ⟨Elkies28.K28Z008.datum546.prime⟩
noncomputable def split : SplitData 694487 where
  t0 := Elkies28.K28Z008.datum546.translatedRoot
  t1 := Elkies28.K28Z008.datum547.translatedRoot
  t2 := Elkies28.K28Z008.datum548.translatedRoot
  exponent := Elkies28.K28Z008.datum546.exponent
  root0 := Elkies28.K28Z008.datum546.root
  root1 := Elkies28.K28Z008.datum547.root
  root2 := Elkies28.K28Z008.datum548.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55963, by decide⟩ ⟨55964, by decide⟩ ⟨55965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142963) = [(55963, 2), (55964, 2), (55965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum546 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum547 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum548 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum546 (mem279 Elkies28.K28Z008.datum546 hm0) ⟨55963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum547 (mem279 Elkies28.K28Z008.datum547 hm1) ⟨55964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum548 (mem279 Elkies28.K28Z008.datum548 hm2) ⟨55965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142963

namespace Row142964
local instance : Fact (Nat.Prime 694511) := ⟨Elkies28.K28Z008.datum549.prime⟩
noncomputable def split : SplitData 694511 where
  t0 := Elkies28.K28Z008.datum549.translatedRoot
  t1 := Elkies28.K28Z008.datum550.translatedRoot
  t2 := Elkies28.K28Z008.datum551.translatedRoot
  exponent := Elkies28.K28Z008.datum549.exponent
  root0 := Elkies28.K28Z008.datum549.root
  root1 := Elkies28.K28Z008.datum550.root
  root2 := Elkies28.K28Z008.datum551.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55966, by decide⟩ ⟨55967, by decide⟩ ⟨55968, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142964) = [(55966, 2), (55967, 2), (55968, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum549 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum550 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum551 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum549 (mem279 Elkies28.K28Z008.datum549 hm0) ⟨55966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum550 (mem279 Elkies28.K28Z008.datum550 hm1) ⟨55967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum551 (mem279 Elkies28.K28Z008.datum551 hm2) ⟨55968, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142964

namespace Row142965
local instance : Fact (Nat.Prime 694567) := ⟨Elkies28.K28Z008.datum555.prime⟩
noncomputable def split : SplitData 694567 where
  t0 := Elkies28.K28Z008.datum555.translatedRoot
  t1 := Elkies28.K28Z008.datum556.translatedRoot
  t2 := Elkies28.K28Z008.datum557.translatedRoot
  exponent := Elkies28.K28Z008.datum555.exponent
  root0 := Elkies28.K28Z008.datum555.root
  root1 := Elkies28.K28Z008.datum556.root
  root2 := Elkies28.K28Z008.datum557.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55972, by decide⟩ ⟨55973, by decide⟩ ⟨55974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142965) = [(55972, 2), (55973, 2), (55974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum555 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum556 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum557 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum555 (mem279 Elkies28.K28Z008.datum555 hm0) ⟨55972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum556 (mem279 Elkies28.K28Z008.datum556 hm1) ⟨55973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum557 (mem279 Elkies28.K28Z008.datum557 hm2) ⟨55974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142965

namespace Row142966
local instance : Fact (Nat.Prime 694609) := ⟨Elkies28.K28Z008.datum561.prime⟩
noncomputable def split : SplitData 694609 where
  t0 := Elkies28.K28Z008.datum561.translatedRoot
  t1 := Elkies28.K28Z008.datum562.translatedRoot
  t2 := Elkies28.K28Z008.datum563.translatedRoot
  exponent := Elkies28.K28Z008.datum561.exponent
  root0 := Elkies28.K28Z008.datum561.root
  root1 := Elkies28.K28Z008.datum562.root
  root2 := Elkies28.K28Z008.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55978, by decide⟩ ⟨55979, by decide⟩ ⟨55980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142966) = [(55978, 2), (55979, 2), (55980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum561 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum562 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum563 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum561 (mem279 Elkies28.K28Z008.datum561 hm0) ⟨55978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum562 (mem279 Elkies28.K28Z008.datum562 hm1) ⟨55979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum563 (mem279 Elkies28.K28Z008.datum563 hm2) ⟨55980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142966

namespace Row142967
local instance : Fact (Nat.Prime 694829) := ⟨Elkies28.K28Z008.datum574.prime⟩
noncomputable def split : SplitData 694829 where
  t0 := Elkies28.K28Z008.datum574.translatedRoot
  t1 := Elkies28.K28Z008.datum575.translatedRoot
  t2 := Elkies28.K28Z008.datum576.translatedRoot
  exponent := Elkies28.K28Z008.datum574.exponent
  root0 := Elkies28.K28Z008.datum574.root
  root1 := Elkies28.K28Z008.datum575.root
  root2 := Elkies28.K28Z008.datum576.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55991, by decide⟩ ⟨55992, by decide⟩ ⟨55993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142967) = [(55991, 2), (55992, 2), (55993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum574 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum575 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum576 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum574 (mem279 Elkies28.K28Z008.datum574 hm0) ⟨55991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum575 (mem279 Elkies28.K28Z008.datum575 hm1) ⟨55992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum576 (mem279 Elkies28.K28Z008.datum576 hm2) ⟨55993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142967

namespace Row142968
local instance : Fact (Nat.Prime 694867) := ⟨Elkies28.K28Z008.datum578.prime⟩
noncomputable def split : SplitData 694867 where
  t0 := Elkies28.K28Z008.datum578.translatedRoot
  t1 := Elkies28.K28Z008.datum579.translatedRoot
  t2 := Elkies28.K28Z008.datum580.translatedRoot
  exponent := Elkies28.K28Z008.datum578.exponent
  root0 := Elkies28.K28Z008.datum578.root
  root1 := Elkies28.K28Z008.datum579.root
  root2 := Elkies28.K28Z008.datum580.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55995, by decide⟩ ⟨55996, by decide⟩ ⟨55997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142968) = [(55995, 2), (55996, 2), (55997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum578 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum579 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum580 ∈ Elkies28.K28C279.rawData := by simp [Elkies28.K28C279.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum578 (mem279 Elkies28.K28Z008.datum578 hm0) ⟨55995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum579 (mem279 Elkies28.K28Z008.datum579 hm1) ⟨55996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum580 (mem279 Elkies28.K28Z008.datum580 hm2) ⟨55997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142968

namespace Row142969
local instance : Fact (Nat.Prime 694997) := ⟨Elkies28.K28Z008.datum585.prime⟩
noncomputable def split : SplitData 694997 where
  t0 := Elkies28.K28Z008.datum585.translatedRoot
  t1 := Elkies28.K28Z008.datum586.translatedRoot
  t2 := Elkies28.K28Z008.datum587.translatedRoot
  exponent := Elkies28.K28Z008.datum585.exponent
  root0 := Elkies28.K28Z008.datum585.root
  root1 := Elkies28.K28Z008.datum586.root
  root2 := Elkies28.K28Z008.datum587.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56002, by decide⟩ ⟨56003, by decide⟩ ⟨56004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142969) = [(56002, 2), (56003, 2), (56004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum585 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum586 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum587 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum585 (mem280 Elkies28.K28Z008.datum585 hm0) ⟨56002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum586 (mem280 Elkies28.K28Z008.datum586 hm1) ⟨56003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum587 (mem280 Elkies28.K28Z008.datum587 hm2) ⟨56004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142969

namespace Row142970
local instance : Fact (Nat.Prime 695069) := ⟨Elkies28.K28Z008.datum593.prime⟩
noncomputable def split : SplitData 695069 where
  t0 := Elkies28.K28Z008.datum593.translatedRoot
  t1 := Elkies28.K28Z008.datum594.translatedRoot
  t2 := Elkies28.K28Z008.datum595.translatedRoot
  exponent := Elkies28.K28Z008.datum593.exponent
  root0 := Elkies28.K28Z008.datum593.root
  root1 := Elkies28.K28Z008.datum594.root
  root2 := Elkies28.K28Z008.datum595.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56010, by decide⟩ ⟨56011, by decide⟩ ⟨56012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142970) = [(56010, 2), (56011, 2), (56012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum593 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum594 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum595 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum593 (mem280 Elkies28.K28Z008.datum593 hm0) ⟨56010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum594 (mem280 Elkies28.K28Z008.datum594 hm1) ⟨56011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum595 (mem280 Elkies28.K28Z008.datum595 hm2) ⟨56012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142970

namespace Row142971
local instance : Fact (Nat.Prime 695087) := ⟨Elkies28.K28Z008.datum597.prime⟩
noncomputable def split : SplitData 695087 where
  t0 := Elkies28.K28Z008.datum597.translatedRoot
  t1 := Elkies28.K28Z008.datum598.translatedRoot
  t2 := Elkies28.K28Z008.datum599.translatedRoot
  exponent := Elkies28.K28Z008.datum597.exponent
  root0 := Elkies28.K28Z008.datum597.root
  root1 := Elkies28.K28Z008.datum598.root
  root2 := Elkies28.K28Z008.datum599.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56014, by decide⟩ ⟨56015, by decide⟩ ⟨56016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142971) = [(56014, 2), (56015, 2), (56016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum597 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum598 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum599 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum597 (mem280 Elkies28.K28Z008.datum597 hm0) ⟨56014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum598 (mem280 Elkies28.K28Z008.datum598 hm1) ⟨56015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum599 (mem280 Elkies28.K28Z008.datum599 hm2) ⟨56016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142971

namespace Row142972
local instance : Fact (Nat.Prime 695111) := ⟨Elkies28.K28Z008.datum601.prime⟩
noncomputable def split : SplitData 695111 where
  t0 := Elkies28.K28Z008.datum601.translatedRoot
  t1 := Elkies28.K28Z008.datum602.translatedRoot
  t2 := Elkies28.K28Z008.datum603.translatedRoot
  exponent := Elkies28.K28Z008.datum601.exponent
  root0 := Elkies28.K28Z008.datum601.root
  root1 := Elkies28.K28Z008.datum602.root
  root2 := Elkies28.K28Z008.datum603.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56018, by decide⟩ ⟨56019, by decide⟩ ⟨56020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142972) = [(56018, 2), (56019, 2), (56020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum601 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum602 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum603 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum601 (mem280 Elkies28.K28Z008.datum601 hm0) ⟨56018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum602 (mem280 Elkies28.K28Z008.datum602 hm1) ⟨56019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum603 (mem280 Elkies28.K28Z008.datum603 hm2) ⟨56020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142972

namespace Row142973
local instance : Fact (Nat.Prime 695131) := ⟨Elkies28.K28Z008.datum604.prime⟩
noncomputable def split : SplitData 695131 where
  t0 := Elkies28.K28Z008.datum604.translatedRoot
  t1 := Elkies28.K28Z008.datum605.translatedRoot
  t2 := Elkies28.K28Z008.datum606.translatedRoot
  exponent := Elkies28.K28Z008.datum604.exponent
  root0 := Elkies28.K28Z008.datum604.root
  root1 := Elkies28.K28Z008.datum605.root
  root2 := Elkies28.K28Z008.datum606.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56021, by decide⟩ ⟨56022, by decide⟩ ⟨56023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142973) = [(56021, 2), (56022, 2), (56023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum604 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum605 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum606 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum604 (mem280 Elkies28.K28Z008.datum604 hm0) ⟨56021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum605 (mem280 Elkies28.K28Z008.datum605 hm1) ⟨56022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum606 (mem280 Elkies28.K28Z008.datum606 hm2) ⟨56023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142973

namespace Row142974
local instance : Fact (Nat.Prime 695369) := ⟨Elkies28.K28Z008.datum619.prime⟩
noncomputable def split : SplitData 695369 where
  t0 := Elkies28.K28Z008.datum619.translatedRoot
  t1 := Elkies28.K28Z008.datum620.translatedRoot
  t2 := Elkies28.K28Z008.datum621.translatedRoot
  exponent := Elkies28.K28Z008.datum619.exponent
  root0 := Elkies28.K28Z008.datum619.root
  root1 := Elkies28.K28Z008.datum620.root
  root2 := Elkies28.K28Z008.datum621.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56036, by decide⟩ ⟨56037, by decide⟩ ⟨56038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142974) = [(56036, 2), (56037, 2), (56038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum619 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum620 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum621 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum619 (mem280 Elkies28.K28Z008.datum619 hm0) ⟨56036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum620 (mem280 Elkies28.K28Z008.datum620 hm1) ⟨56037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum621 (mem280 Elkies28.K28Z008.datum621 hm2) ⟨56038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142974

namespace Row142975
local instance : Fact (Nat.Prime 695389) := ⟨Elkies28.K28Z008.datum624.prime⟩
noncomputable def split : SplitData 695389 where
  t0 := Elkies28.K28Z008.datum624.translatedRoot
  t1 := Elkies28.K28Z008.datum625.translatedRoot
  t2 := Elkies28.K28Z008.datum626.translatedRoot
  exponent := Elkies28.K28Z008.datum624.exponent
  root0 := Elkies28.K28Z008.datum624.root
  root1 := Elkies28.K28Z008.datum625.root
  root2 := Elkies28.K28Z008.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56041, by decide⟩ ⟨56042, by decide⟩ ⟨56043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142975) = [(56041, 2), (56042, 2), (56043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum624 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum625 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum626 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum624 (mem280 Elkies28.K28Z008.datum624 hm0) ⟨56041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum625 (mem280 Elkies28.K28Z008.datum625 hm1) ⟨56042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum626 (mem280 Elkies28.K28Z008.datum626 hm2) ⟨56043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142975

namespace Row142976
local instance : Fact (Nat.Prime 695447) := ⟨Elkies28.K28Z008.datum630.prime⟩
noncomputable def split : SplitData 695447 where
  t0 := Elkies28.K28Z008.datum630.translatedRoot
  t1 := Elkies28.K28Z008.datum631.translatedRoot
  t2 := Elkies28.K28Z008.datum632.translatedRoot
  exponent := Elkies28.K28Z008.datum630.exponent
  root0 := Elkies28.K28Z008.datum630.root
  root1 := Elkies28.K28Z008.datum631.root
  root2 := Elkies28.K28Z008.datum632.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56047, by decide⟩ ⟨56048, by decide⟩ ⟨56049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142976) = [(56047, 2), (56048, 2), (56049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum630 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum631 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum632 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum630 (mem280 Elkies28.K28Z008.datum630 hm0) ⟨56047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum631 (mem280 Elkies28.K28Z008.datum631 hm1) ⟨56048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum632 (mem280 Elkies28.K28Z008.datum632 hm2) ⟨56049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142976

namespace Row142977
local instance : Fact (Nat.Prime 695573) := ⟨Elkies28.K28Z008.datum635.prime⟩
noncomputable def split : SplitData 695573 where
  t0 := Elkies28.K28Z008.datum635.translatedRoot
  t1 := Elkies28.K28Z008.datum636.translatedRoot
  t2 := Elkies28.K28Z008.datum637.translatedRoot
  exponent := Elkies28.K28Z008.datum635.exponent
  root0 := Elkies28.K28Z008.datum635.root
  root1 := Elkies28.K28Z008.datum636.root
  root2 := Elkies28.K28Z008.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56052, by decide⟩ ⟨56053, by decide⟩ ⟨56054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142977) = [(56052, 2), (56053, 2), (56054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum635 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum636 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum637 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum635 (mem280 Elkies28.K28Z008.datum635 hm0) ⟨56052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum636 (mem280 Elkies28.K28Z008.datum636 hm1) ⟨56053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum637 (mem280 Elkies28.K28Z008.datum637 hm2) ⟨56054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142977

namespace Row142978
local instance : Fact (Nat.Prime 695593) := ⟨Elkies28.K28Z008.datum638.prime⟩
noncomputable def split : SplitData 695593 where
  t0 := Elkies28.K28Z008.datum638.translatedRoot
  t1 := Elkies28.K28Z008.datum639.translatedRoot
  t2 := Elkies28.K28Z008.datum640.translatedRoot
  exponent := Elkies28.K28Z008.datum638.exponent
  root0 := Elkies28.K28Z008.datum638.root
  root1 := Elkies28.K28Z008.datum639.root
  root2 := Elkies28.K28Z008.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56055, by decide⟩ ⟨56056, by decide⟩ ⟨56057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142978) = [(56055, 2), (56056, 2), (56057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum638 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum639 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum640 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum638 (mem280 Elkies28.K28Z008.datum638 hm0) ⟨56055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum639 (mem280 Elkies28.K28Z008.datum639 hm1) ⟨56056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum640 (mem280 Elkies28.K28Z008.datum640 hm2) ⟨56057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142978

namespace Row142979
local instance : Fact (Nat.Prime 695663) := ⟨Elkies28.K28Z008.datum646.prime⟩
noncomputable def split : SplitData 695663 where
  t0 := Elkies28.K28Z008.datum646.translatedRoot
  t1 := Elkies28.K28Z008.datum647.translatedRoot
  t2 := Elkies28.K28Z008.datum648.translatedRoot
  exponent := Elkies28.K28Z008.datum646.exponent
  root0 := Elkies28.K28Z008.datum646.root
  root1 := Elkies28.K28Z008.datum647.root
  root2 := Elkies28.K28Z008.datum648.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56063, by decide⟩ ⟨56064, by decide⟩ ⟨56065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142979) = [(56063, 2), (56064, 2), (56065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum646 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum647 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum648 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum646 (mem280 Elkies28.K28Z008.datum646 hm0) ⟨56063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum647 (mem280 Elkies28.K28Z008.datum647 hm1) ⟨56064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum648 (mem280 Elkies28.K28Z008.datum648 hm2) ⟨56065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142979

namespace Row142980
local instance : Fact (Nat.Prime 696083) := ⟨Elkies28.K28Z008.datum665.prime⟩
noncomputable def split : SplitData 696083 where
  t0 := Elkies28.K28Z008.datum665.translatedRoot
  t1 := Elkies28.K28Z008.datum666.translatedRoot
  t2 := Elkies28.K28Z008.datum667.translatedRoot
  exponent := Elkies28.K28Z008.datum665.exponent
  root0 := Elkies28.K28Z008.datum665.root
  root1 := Elkies28.K28Z008.datum666.root
  root2 := Elkies28.K28Z008.datum667.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56082, by decide⟩ ⟨56083, by decide⟩ ⟨56084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142980) = [(56082, 2), (56083, 2), (56084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum665 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum666 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum667 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum665 (mem280 Elkies28.K28Z008.datum665 hm0) ⟨56082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum666 (mem280 Elkies28.K28Z008.datum666 hm1) ⟨56083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum667 (mem280 Elkies28.K28Z008.datum667 hm2) ⟨56084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142980

namespace Row142981
local instance : Fact (Nat.Prime 696181) := ⟨Elkies28.K28Z008.datum670.prime⟩
noncomputable def split : SplitData 696181 where
  t0 := Elkies28.K28Z008.datum670.translatedRoot
  t1 := Elkies28.K28Z008.datum671.translatedRoot
  t2 := Elkies28.K28Z008.datum672.translatedRoot
  exponent := Elkies28.K28Z008.datum670.exponent
  root0 := Elkies28.K28Z008.datum670.root
  root1 := Elkies28.K28Z008.datum671.root
  root2 := Elkies28.K28Z008.datum672.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56087, by decide⟩ ⟨56088, by decide⟩ ⟨56089, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142981) = [(56087, 2), (56088, 2), (56089, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum670 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum671 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum672 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum670 (mem280 Elkies28.K28Z008.datum670 hm0) ⟨56087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum671 (mem280 Elkies28.K28Z008.datum671 hm1) ⟨56088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum672 (mem280 Elkies28.K28Z008.datum672 hm2) ⟨56089, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142981

namespace Row142982
local instance : Fact (Nat.Prime 696271) := ⟨Elkies28.K28Z008.datum674.prime⟩
noncomputable def split : SplitData 696271 where
  t0 := Elkies28.K28Z008.datum674.translatedRoot
  t1 := Elkies28.K28Z008.datum675.translatedRoot
  t2 := Elkies28.K28Z008.datum676.translatedRoot
  exponent := Elkies28.K28Z008.datum674.exponent
  root0 := Elkies28.K28Z008.datum674.root
  root1 := Elkies28.K28Z008.datum675.root
  root2 := Elkies28.K28Z008.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56091, by decide⟩ ⟨56092, by decide⟩ ⟨56093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142982) = [(56091, 2), (56092, 2), (56093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum674 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum675 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum676 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum674 (mem280 Elkies28.K28Z008.datum674 hm0) ⟨56091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum675 (mem280 Elkies28.K28Z008.datum675 hm1) ⟨56092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum676 (mem280 Elkies28.K28Z008.datum676 hm2) ⟨56093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142982

namespace Row142983
local instance : Fact (Nat.Prime 696317) := ⟨Elkies28.K28Z008.datum677.prime⟩
noncomputable def split : SplitData 696317 where
  t0 := Elkies28.K28Z008.datum677.translatedRoot
  t1 := Elkies28.K28Z008.datum678.translatedRoot
  t2 := Elkies28.K28Z008.datum679.translatedRoot
  exponent := Elkies28.K28Z008.datum677.exponent
  root0 := Elkies28.K28Z008.datum677.root
  root1 := Elkies28.K28Z008.datum678.root
  root2 := Elkies28.K28Z008.datum679.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56094, by decide⟩ ⟨56095, by decide⟩ ⟨56096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142983) = [(56094, 2), (56095, 2), (56096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum677 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum678 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum679 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum677 (mem280 Elkies28.K28Z008.datum677 hm0) ⟨56094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum678 (mem280 Elkies28.K28Z008.datum678 hm1) ⟨56095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum679 (mem280 Elkies28.K28Z008.datum679 hm2) ⟨56096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142983

namespace Row142984
local instance : Fact (Nat.Prime 696361) := ⟨Elkies28.K28Z008.datum682.prime⟩
noncomputable def split : SplitData 696361 where
  t0 := Elkies28.K28Z008.datum682.translatedRoot
  t1 := Elkies28.K28Z008.datum683.translatedRoot
  t2 := Elkies28.K28Z008.datum684.translatedRoot
  exponent := Elkies28.K28Z008.datum682.exponent
  root0 := Elkies28.K28Z008.datum682.root
  root1 := Elkies28.K28Z008.datum683.root
  root2 := Elkies28.K28Z008.datum684.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56099, by decide⟩ ⟨56100, by decide⟩ ⟨56101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142984) = [(56099, 2), (56100, 2), (56101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum682 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum683 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum684 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum682 (mem280 Elkies28.K28Z008.datum682 hm0) ⟨56099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum683 (mem280 Elkies28.K28Z008.datum683 hm1) ⟨56100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum684 (mem280 Elkies28.K28Z008.datum684 hm2) ⟨56101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142984

namespace Row142985
local instance : Fact (Nat.Prime 696403) := ⟨Elkies28.K28Z008.datum685.prime⟩
noncomputable def split : SplitData 696403 where
  t0 := Elkies28.K28Z008.datum685.translatedRoot
  t1 := Elkies28.K28Z008.datum686.translatedRoot
  t2 := Elkies28.K28Z008.datum687.translatedRoot
  exponent := Elkies28.K28Z008.datum685.exponent
  root0 := Elkies28.K28Z008.datum685.root
  root1 := Elkies28.K28Z008.datum686.root
  root2 := Elkies28.K28Z008.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56102, by decide⟩ ⟨56103, by decide⟩ ⟨56104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142985) = [(56102, 2), (56103, 2), (56104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum685 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum686 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum687 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum685 (mem280 Elkies28.K28Z008.datum685 hm0) ⟨56102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum686 (mem280 Elkies28.K28Z008.datum686 hm1) ⟨56103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum687 (mem280 Elkies28.K28Z008.datum687 hm2) ⟨56104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142985

namespace Row142986
local instance : Fact (Nat.Prime 696517) := ⟨Elkies28.K28Z008.datum693.prime⟩
noncomputable def split : SplitData 696517 where
  t0 := Elkies28.K28Z008.datum693.translatedRoot
  t1 := Elkies28.K28Z008.datum694.translatedRoot
  t2 := Elkies28.K28Z008.datum695.translatedRoot
  exponent := Elkies28.K28Z008.datum693.exponent
  root0 := Elkies28.K28Z008.datum693.root
  root1 := Elkies28.K28Z008.datum694.root
  root2 := Elkies28.K28Z008.datum695.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56110, by decide⟩ ⟨56111, by decide⟩ ⟨56112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142986) = [(56110, 2), (56111, 2), (56112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum693 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum694 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum695 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum693 (mem280 Elkies28.K28Z008.datum693 hm0) ⟨56110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum694 (mem280 Elkies28.K28Z008.datum694 hm1) ⟨56111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum695 (mem280 Elkies28.K28Z008.datum695 hm2) ⟨56112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142986

namespace Row142987
local instance : Fact (Nat.Prime 696569) := ⟨Elkies28.K28Z008.datum697.prime⟩
noncomputable def split : SplitData 696569 where
  t0 := Elkies28.K28Z008.datum697.translatedRoot
  t1 := Elkies28.K28Z008.datum698.translatedRoot
  t2 := Elkies28.K28Z008.datum699.translatedRoot
  exponent := Elkies28.K28Z008.datum697.exponent
  root0 := Elkies28.K28Z008.datum697.root
  root1 := Elkies28.K28Z008.datum698.root
  root2 := Elkies28.K28Z008.datum699.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56114, by decide⟩ ⟨56115, by decide⟩ ⟨56116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142987) = [(56114, 2), (56115, 2), (56116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum697 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum698 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum699 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum697 (mem280 Elkies28.K28Z008.datum697 hm0) ⟨56114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum698 (mem280 Elkies28.K28Z008.datum698 hm1) ⟨56115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum699 (mem280 Elkies28.K28Z008.datum699 hm2) ⟨56116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142987

namespace Row142988
local instance : Fact (Nat.Prime 696809) := ⟨Elkies28.K28Z008.datum709.prime⟩
noncomputable def split : SplitData 696809 where
  t0 := Elkies28.K28Z008.datum709.translatedRoot
  t1 := Elkies28.K28Z008.datum710.translatedRoot
  t2 := Elkies28.K28Z008.datum711.translatedRoot
  exponent := Elkies28.K28Z008.datum709.exponent
  root0 := Elkies28.K28Z008.datum709.root
  root1 := Elkies28.K28Z008.datum710.root
  root2 := Elkies28.K28Z008.datum711.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56126, by decide⟩ ⟨56127, by decide⟩ ⟨56128, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142988) = [(56126, 2), (56127, 2), (56128, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum709 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum710 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum711 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum709 (mem280 Elkies28.K28Z008.datum709 hm0) ⟨56126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum710 (mem280 Elkies28.K28Z008.datum710 hm1) ⟨56127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum711 (mem280 Elkies28.K28Z008.datum711 hm2) ⟨56128, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142988

namespace Row142989
local instance : Fact (Nat.Prime 696811) := ⟨Elkies28.K28Z008.datum712.prime⟩
noncomputable def split : SplitData 696811 where
  t0 := Elkies28.K28Z008.datum712.translatedRoot
  t1 := Elkies28.K28Z008.datum713.translatedRoot
  t2 := Elkies28.K28Z008.datum714.translatedRoot
  exponent := Elkies28.K28Z008.datum712.exponent
  root0 := Elkies28.K28Z008.datum712.root
  root1 := Elkies28.K28Z008.datum713.root
  root2 := Elkies28.K28Z008.datum714.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56129, by decide⟩ ⟨56130, by decide⟩ ⟨56131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142989) = [(56129, 2), (56130, 2), (56131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum712 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum713 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum714 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum712 (mem280 Elkies28.K28Z008.datum712 hm0) ⟨56129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum713 (mem280 Elkies28.K28Z008.datum713 hm1) ⟨56130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum714 (mem280 Elkies28.K28Z008.datum714 hm2) ⟨56131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142989

namespace Row142990
local instance : Fact (Nat.Prime 696833) := ⟨Elkies28.K28Z008.datum716.prime⟩
noncomputable def split : SplitData 696833 where
  t0 := Elkies28.K28Z008.datum716.translatedRoot
  t1 := Elkies28.K28Z008.datum717.translatedRoot
  t2 := Elkies28.K28Z008.datum718.translatedRoot
  exponent := Elkies28.K28Z008.datum716.exponent
  root0 := Elkies28.K28Z008.datum716.root
  root1 := Elkies28.K28Z008.datum717.root
  root2 := Elkies28.K28Z008.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56133, by decide⟩ ⟨56134, by decide⟩ ⟨56135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142990) = [(56133, 2), (56134, 2), (56135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum716 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum717 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum718 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum716 (mem280 Elkies28.K28Z008.datum716 hm0) ⟨56133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum717 (mem280 Elkies28.K28Z008.datum717 hm1) ⟨56134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum718 (mem280 Elkies28.K28Z008.datum718 hm2) ⟨56135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142990

namespace Row142991
local instance : Fact (Nat.Prime 696853) := ⟨Elkies28.K28Z008.datum720.prime⟩
noncomputable def split : SplitData 696853 where
  t0 := Elkies28.K28Z008.datum720.translatedRoot
  t1 := Elkies28.K28Z008.datum721.translatedRoot
  t2 := Elkies28.K28Z008.datum722.translatedRoot
  exponent := Elkies28.K28Z008.datum720.exponent
  root0 := Elkies28.K28Z008.datum720.root
  root1 := Elkies28.K28Z008.datum721.root
  root2 := Elkies28.K28Z008.datum722.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56137, by decide⟩ ⟨56138, by decide⟩ ⟨56139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142991) = [(56137, 2), (56138, 2), (56139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum720 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum721 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum722 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum720 (mem280 Elkies28.K28Z008.datum720 hm0) ⟨56137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum721 (mem280 Elkies28.K28Z008.datum721 hm1) ⟨56138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum722 (mem280 Elkies28.K28Z008.datum722 hm2) ⟨56139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142991

namespace Row142992
local instance : Fact (Nat.Prime 696937) := ⟨Elkies28.K28Z008.datum726.prime⟩
noncomputable def split : SplitData 696937 where
  t0 := Elkies28.K28Z008.datum726.translatedRoot
  t1 := Elkies28.K28Z008.datum727.translatedRoot
  t2 := Elkies28.K28Z008.datum728.translatedRoot
  exponent := Elkies28.K28Z008.datum726.exponent
  root0 := Elkies28.K28Z008.datum726.root
  root1 := Elkies28.K28Z008.datum727.root
  root2 := Elkies28.K28Z008.datum728.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56143, by decide⟩ ⟨56144, by decide⟩ ⟨56145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142992) = [(56143, 2), (56144, 2), (56145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum726 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum727 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum728 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum726 (mem280 Elkies28.K28Z008.datum726 hm0) ⟨56143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum727 (mem280 Elkies28.K28Z008.datum727 hm1) ⟨56144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum728 (mem280 Elkies28.K28Z008.datum728 hm2) ⟨56145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142992

namespace Row142993
local instance : Fact (Nat.Prime 696961) := ⟨Elkies28.K28Z008.datum729.prime⟩
noncomputable def split : SplitData 696961 where
  t0 := Elkies28.K28Z008.datum729.translatedRoot
  t1 := Elkies28.K28Z008.datum730.translatedRoot
  t2 := Elkies28.K28Z008.datum731.translatedRoot
  exponent := Elkies28.K28Z008.datum729.exponent
  root0 := Elkies28.K28Z008.datum729.root
  root1 := Elkies28.K28Z008.datum730.root
  root2 := Elkies28.K28Z008.datum731.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56146, by decide⟩ ⟨56147, by decide⟩ ⟨56148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142993) = [(56146, 2), (56147, 2), (56148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum729 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum730 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum731 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum729 (mem280 Elkies28.K28Z008.datum729 hm0) ⟨56146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum730 (mem280 Elkies28.K28Z008.datum730 hm1) ⟨56147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum731 (mem280 Elkies28.K28Z008.datum731 hm2) ⟨56148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142993

namespace Row142994
local instance : Fact (Nat.Prime 697033) := ⟨Elkies28.K28Z008.datum736.prime⟩
noncomputable def split : SplitData 697033 where
  t0 := Elkies28.K28Z008.datum736.translatedRoot
  t1 := Elkies28.K28Z008.datum737.translatedRoot
  t2 := Elkies28.K28Z008.datum738.translatedRoot
  exponent := Elkies28.K28Z008.datum736.exponent
  root0 := Elkies28.K28Z008.datum736.root
  root1 := Elkies28.K28Z008.datum737.root
  root2 := Elkies28.K28Z008.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56153, by decide⟩ ⟨56154, by decide⟩ ⟨56155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142994) = [(56153, 2), (56154, 2), (56155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum736 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum737 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum738 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum736 (mem280 Elkies28.K28Z008.datum736 hm0) ⟨56153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum737 (mem280 Elkies28.K28Z008.datum737 hm1) ⟨56154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum738 (mem280 Elkies28.K28Z008.datum738 hm2) ⟨56155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142994

namespace Row142995
local instance : Fact (Nat.Prime 697069) := ⟨Elkies28.K28Z008.datum741.prime⟩
noncomputable def split : SplitData 697069 where
  t0 := Elkies28.K28Z008.datum741.translatedRoot
  t1 := Elkies28.K28Z008.datum742.translatedRoot
  t2 := Elkies28.K28Z008.datum743.translatedRoot
  exponent := Elkies28.K28Z008.datum741.exponent
  root0 := Elkies28.K28Z008.datum741.root
  root1 := Elkies28.K28Z008.datum742.root
  root2 := Elkies28.K28Z008.datum743.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56158, by decide⟩ ⟨56159, by decide⟩ ⟨56160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142995) = [(56158, 2), (56159, 2), (56160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum741 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum742 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum743 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum741 (mem280 Elkies28.K28Z008.datum741 hm0) ⟨56158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum742 (mem280 Elkies28.K28Z008.datum742 hm1) ⟨56159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum743 (mem280 Elkies28.K28Z008.datum743 hm2) ⟨56160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142995

namespace Row142996
local instance : Fact (Nat.Prime 697093) := ⟨Elkies28.K28Z008.datum746.prime⟩
noncomputable def split : SplitData 697093 where
  t0 := Elkies28.K28Z008.datum746.translatedRoot
  t1 := Elkies28.K28Z008.datum747.translatedRoot
  t2 := Elkies28.K28Z008.datum748.translatedRoot
  exponent := Elkies28.K28Z008.datum746.exponent
  root0 := Elkies28.K28Z008.datum746.root
  root1 := Elkies28.K28Z008.datum747.root
  root2 := Elkies28.K28Z008.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56163, by decide⟩ ⟨56164, by decide⟩ ⟨56165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142996) = [(56163, 2), (56164, 2), (56165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum746 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum747 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum748 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum746 (mem280 Elkies28.K28Z008.datum746 hm0) ⟨56163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum747 (mem280 Elkies28.K28Z008.datum747 hm1) ⟨56164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum748 (mem280 Elkies28.K28Z008.datum748 hm2) ⟨56165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142996

namespace Row142997
local instance : Fact (Nat.Prime 697111) := ⟨Elkies28.K28Z008.datum749.prime⟩
noncomputable def split : SplitData 697111 where
  t0 := Elkies28.K28Z008.datum749.translatedRoot
  t1 := Elkies28.K28Z008.datum750.translatedRoot
  t2 := Elkies28.K28Z008.datum751.translatedRoot
  exponent := Elkies28.K28Z008.datum749.exponent
  root0 := Elkies28.K28Z008.datum749.root
  root1 := Elkies28.K28Z008.datum750.root
  root2 := Elkies28.K28Z008.datum751.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56166, by decide⟩ ⟨56167, by decide⟩ ⟨56168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142997) = [(56166, 2), (56167, 2), (56168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum749 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum750 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum751 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum749 (mem280 Elkies28.K28Z008.datum749 hm0) ⟨56166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum750 (mem280 Elkies28.K28Z008.datum750 hm1) ⟨56167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum751 (mem280 Elkies28.K28Z008.datum751 hm2) ⟨56168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142997

namespace Row142998
local instance : Fact (Nat.Prime 697441) := ⟨Elkies28.K28Z008.datum764.prime⟩
noncomputable def split : SplitData 697441 where
  t0 := Elkies28.K28Z008.datum764.translatedRoot
  t1 := Elkies28.K28Z008.datum765.translatedRoot
  t2 := Elkies28.K28Z008.datum766.translatedRoot
  exponent := Elkies28.K28Z008.datum764.exponent
  root0 := Elkies28.K28Z008.datum764.root
  root1 := Elkies28.K28Z008.datum765.root
  root2 := Elkies28.K28Z008.datum766.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56181, by decide⟩ ⟨56182, by decide⟩ ⟨56183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142998) = [(56181, 2), (56182, 2), (56183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum764 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum765 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum766 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum764 (mem280 Elkies28.K28Z008.datum764 hm0) ⟨56181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum765 (mem280 Elkies28.K28Z008.datum765 hm1) ⟨56182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum766 (mem280 Elkies28.K28Z008.datum766 hm2) ⟨56183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142998

namespace Row142999
local instance : Fact (Nat.Prime 697519) := ⟨Elkies28.K28Z008.datum772.prime⟩
noncomputable def split : SplitData 697519 where
  t0 := Elkies28.K28Z008.datum772.translatedRoot
  t1 := Elkies28.K28Z008.datum773.translatedRoot
  t2 := Elkies28.K28Z008.datum774.translatedRoot
  exponent := Elkies28.K28Z008.datum772.exponent
  root0 := Elkies28.K28Z008.datum772.root
  root1 := Elkies28.K28Z008.datum773.root
  root2 := Elkies28.K28Z008.datum774.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56189, by decide⟩ ⟨56190, by decide⟩ ⟨56191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142999) = [(56189, 2), (56190, 2), (56191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum772 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum773 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum774 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum772 (mem280 Elkies28.K28Z008.datum772 hm0) ⟨56189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum773 (mem280 Elkies28.K28Z008.datum773 hm1) ⟨56190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum774 (mem280 Elkies28.K28Z008.datum774 hm2) ⟨56191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142999

namespace Row143000
local instance : Fact (Nat.Prime 697601) := ⟨Elkies28.K28Z008.datum778.prime⟩
noncomputable def split : SplitData 697601 where
  t0 := Elkies28.K28Z008.datum778.translatedRoot
  t1 := Elkies28.K28Z008.datum779.translatedRoot
  t2 := Elkies28.K28Z008.datum780.translatedRoot
  exponent := Elkies28.K28Z008.datum778.exponent
  root0 := Elkies28.K28Z008.datum778.root
  root1 := Elkies28.K28Z008.datum779.root
  root2 := Elkies28.K28Z008.datum780.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56195, by decide⟩ ⟨56196, by decide⟩ ⟨56197, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143000) = [(56195, 2), (56196, 2), (56197, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum778 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum779 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum780 ∈ Elkies28.K28C280.rawData := by simp [Elkies28.K28C280.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum778 (mem280 Elkies28.K28Z008.datum778 hm0) ⟨56195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum779 (mem280 Elkies28.K28Z008.datum779 hm1) ⟨56196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum780 (mem280 Elkies28.K28Z008.datum780 hm2) ⟨56197, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143000

namespace Row143001
local instance : Fact (Nat.Prime 697681) := ⟨Elkies28.K28Z008.datum783.prime⟩
noncomputable def split : SplitData 697681 where
  t0 := Elkies28.K28Z008.datum783.translatedRoot
  t1 := Elkies28.K28Z008.datum784.translatedRoot
  t2 := Elkies28.K28Z008.datum785.translatedRoot
  exponent := Elkies28.K28Z008.datum783.exponent
  root0 := Elkies28.K28Z008.datum783.root
  root1 := Elkies28.K28Z008.datum784.root
  root2 := Elkies28.K28Z008.datum785.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56200, by decide⟩ ⟨56201, by decide⟩ ⟨56202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143001) = [(56200, 2), (56201, 2), (56202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum783 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum784 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum785 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum783 (mem281 Elkies28.K28Z008.datum783 hm0) ⟨56200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum784 (mem281 Elkies28.K28Z008.datum784 hm1) ⟨56201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum785 (mem281 Elkies28.K28Z008.datum785 hm2) ⟨56202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143001

namespace Row143002
local instance : Fact (Nat.Prime 697727) := ⟨Elkies28.K28Z008.datum787.prime⟩
noncomputable def split : SplitData 697727 where
  t0 := Elkies28.K28Z008.datum787.translatedRoot
  t1 := Elkies28.K28Z008.datum788.translatedRoot
  t2 := Elkies28.K28Z008.datum789.translatedRoot
  exponent := Elkies28.K28Z008.datum787.exponent
  root0 := Elkies28.K28Z008.datum787.root
  root1 := Elkies28.K28Z008.datum788.root
  root2 := Elkies28.K28Z008.datum789.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56204, by decide⟩ ⟨56205, by decide⟩ ⟨56206, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143002) = [(56204, 2), (56205, 2), (56206, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum787 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum788 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum789 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum787 (mem281 Elkies28.K28Z008.datum787 hm0) ⟨56204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum788 (mem281 Elkies28.K28Z008.datum788 hm1) ⟨56205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum789 (mem281 Elkies28.K28Z008.datum789 hm2) ⟨56206, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143002

namespace Row143003
local instance : Fact (Nat.Prime 697937) := ⟨Elkies28.K28Z008.datum796.prime⟩
noncomputable def split : SplitData 697937 where
  t0 := Elkies28.K28Z008.datum796.translatedRoot
  t1 := Elkies28.K28Z008.datum797.translatedRoot
  t2 := Elkies28.K28Z008.datum798.translatedRoot
  exponent := Elkies28.K28Z008.datum796.exponent
  root0 := Elkies28.K28Z008.datum796.root
  root1 := Elkies28.K28Z008.datum797.root
  root2 := Elkies28.K28Z008.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56213, by decide⟩ ⟨56214, by decide⟩ ⟨56215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143003) = [(56213, 2), (56214, 2), (56215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum796 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum797 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum798 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum796 (mem281 Elkies28.K28Z008.datum796 hm0) ⟨56213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum797 (mem281 Elkies28.K28Z008.datum797 hm1) ⟨56214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum798 (mem281 Elkies28.K28Z008.datum798 hm2) ⟨56215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143003

namespace Row143004
local instance : Fact (Nat.Prime 697993) := ⟨Elkies28.K28Z008.datum801.prime⟩
noncomputable def split : SplitData 697993 where
  t0 := Elkies28.K28Z008.datum801.translatedRoot
  t1 := Elkies28.K28Z008.datum802.translatedRoot
  t2 := Elkies28.K28Z008.datum803.translatedRoot
  exponent := Elkies28.K28Z008.datum801.exponent
  root0 := Elkies28.K28Z008.datum801.root
  root1 := Elkies28.K28Z008.datum802.root
  root2 := Elkies28.K28Z008.datum803.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56218, by decide⟩ ⟨56219, by decide⟩ ⟨56220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143004) = [(56218, 2), (56219, 2), (56220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum801 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum802 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum803 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum801 (mem281 Elkies28.K28Z008.datum801 hm0) ⟨56218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum802 (mem281 Elkies28.K28Z008.datum802 hm1) ⟨56219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum803 (mem281 Elkies28.K28Z008.datum803 hm2) ⟨56220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143004

namespace Row143005
local instance : Fact (Nat.Prime 698183) := ⟨Elkies28.K28Z008.datum811.prime⟩
noncomputable def split : SplitData 698183 where
  t0 := Elkies28.K28Z008.datum811.translatedRoot
  t1 := Elkies28.K28Z008.datum812.translatedRoot
  t2 := Elkies28.K28Z008.datum813.translatedRoot
  exponent := Elkies28.K28Z008.datum811.exponent
  root0 := Elkies28.K28Z008.datum811.root
  root1 := Elkies28.K28Z008.datum812.root
  root2 := Elkies28.K28Z008.datum813.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56228, by decide⟩ ⟨56229, by decide⟩ ⟨56230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143005) = [(56228, 2), (56229, 2), (56230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum811 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum812 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum813 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum811 (mem281 Elkies28.K28Z008.datum811 hm0) ⟨56228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum812 (mem281 Elkies28.K28Z008.datum812 hm1) ⟨56229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum813 (mem281 Elkies28.K28Z008.datum813 hm2) ⟨56230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143005

namespace Row143006
local instance : Fact (Nat.Prime 698293) := ⟨Elkies28.K28Z008.datum820.prime⟩
noncomputable def split : SplitData 698293 where
  t0 := Elkies28.K28Z008.datum820.translatedRoot
  t1 := Elkies28.K28Z008.datum821.translatedRoot
  t2 := Elkies28.K28Z008.datum822.translatedRoot
  exponent := Elkies28.K28Z008.datum820.exponent
  root0 := Elkies28.K28Z008.datum820.root
  root1 := Elkies28.K28Z008.datum821.root
  root2 := Elkies28.K28Z008.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56237, by decide⟩ ⟨56238, by decide⟩ ⟨56239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143006) = [(56237, 2), (56238, 2), (56239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum820 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum821 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum822 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum820 (mem281 Elkies28.K28Z008.datum820 hm0) ⟨56237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum821 (mem281 Elkies28.K28Z008.datum821 hm1) ⟨56238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum822 (mem281 Elkies28.K28Z008.datum822 hm2) ⟨56239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143006

namespace Row143007
local instance : Fact (Nat.Prime 698413) := ⟨Elkies28.K28Z008.datum825.prime⟩
noncomputable def split : SplitData 698413 where
  t0 := Elkies28.K28Z008.datum825.translatedRoot
  t1 := Elkies28.K28Z008.datum826.translatedRoot
  t2 := Elkies28.K28Z008.datum827.translatedRoot
  exponent := Elkies28.K28Z008.datum825.exponent
  root0 := Elkies28.K28Z008.datum825.root
  root1 := Elkies28.K28Z008.datum826.root
  root2 := Elkies28.K28Z008.datum827.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56242, by decide⟩ ⟨56243, by decide⟩ ⟨56244, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143007) = [(56242, 2), (56243, 2), (56244, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum825 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum826 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum827 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum825 (mem281 Elkies28.K28Z008.datum825 hm0) ⟨56242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum826 (mem281 Elkies28.K28Z008.datum826 hm1) ⟨56243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum827 (mem281 Elkies28.K28Z008.datum827 hm2) ⟨56244, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143007

namespace Row143008
local instance : Fact (Nat.Prime 698507) := ⟨Elkies28.K28Z008.datum833.prime⟩
noncomputable def split : SplitData 698507 where
  t0 := Elkies28.K28Z008.datum833.translatedRoot
  t1 := Elkies28.K28Z008.datum834.translatedRoot
  t2 := Elkies28.K28Z008.datum835.translatedRoot
  exponent := Elkies28.K28Z008.datum833.exponent
  root0 := Elkies28.K28Z008.datum833.root
  root1 := Elkies28.K28Z008.datum834.root
  root2 := Elkies28.K28Z008.datum835.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56250, by decide⟩ ⟨56251, by decide⟩ ⟨56252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143008) = [(56250, 2), (56251, 2), (56252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum833 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum834 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum835 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum833 (mem281 Elkies28.K28Z008.datum833 hm0) ⟨56250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum834 (mem281 Elkies28.K28Z008.datum834 hm1) ⟨56251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum835 (mem281 Elkies28.K28Z008.datum835 hm2) ⟨56252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143008

namespace Row143009
local instance : Fact (Nat.Prime 698521) := ⟨Elkies28.K28Z008.datum836.prime⟩
noncomputable def split : SplitData 698521 where
  t0 := Elkies28.K28Z008.datum836.translatedRoot
  t1 := Elkies28.K28Z008.datum837.translatedRoot
  t2 := Elkies28.K28Z008.datum838.translatedRoot
  exponent := Elkies28.K28Z008.datum836.exponent
  root0 := Elkies28.K28Z008.datum836.root
  root1 := Elkies28.K28Z008.datum837.root
  root2 := Elkies28.K28Z008.datum838.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56253, by decide⟩ ⟨56254, by decide⟩ ⟨56255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143009) = [(56253, 2), (56254, 2), (56255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum836 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum837 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum838 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum836 (mem281 Elkies28.K28Z008.datum836 hm0) ⟨56253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum837 (mem281 Elkies28.K28Z008.datum837 hm1) ⟨56254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum838 (mem281 Elkies28.K28Z008.datum838 hm2) ⟨56255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143009

namespace Row143010
local instance : Fact (Nat.Prime 698567) := ⟨Elkies28.K28Z008.datum841.prime⟩
noncomputable def split : SplitData 698567 where
  t0 := Elkies28.K28Z008.datum841.translatedRoot
  t1 := Elkies28.K28Z008.datum842.translatedRoot
  t2 := Elkies28.K28Z008.datum843.translatedRoot
  exponent := Elkies28.K28Z008.datum841.exponent
  root0 := Elkies28.K28Z008.datum841.root
  root1 := Elkies28.K28Z008.datum842.root
  root2 := Elkies28.K28Z008.datum843.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56258, by decide⟩ ⟨56259, by decide⟩ ⟨56260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143010) = [(56258, 2), (56259, 2), (56260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum841 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum842 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum843 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum841 (mem281 Elkies28.K28Z008.datum841 hm0) ⟨56258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum842 (mem281 Elkies28.K28Z008.datum842 hm1) ⟨56259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum843 (mem281 Elkies28.K28Z008.datum843 hm2) ⟨56260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143010

namespace Row143011
local instance : Fact (Nat.Prime 698653) := ⟨Elkies28.K28Z008.datum845.prime⟩
noncomputable def split : SplitData 698653 where
  t0 := Elkies28.K28Z008.datum845.translatedRoot
  t1 := Elkies28.K28Z008.datum846.translatedRoot
  t2 := Elkies28.K28Z008.datum847.translatedRoot
  exponent := Elkies28.K28Z008.datum845.exponent
  root0 := Elkies28.K28Z008.datum845.root
  root1 := Elkies28.K28Z008.datum846.root
  root2 := Elkies28.K28Z008.datum847.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56262, by decide⟩ ⟨56263, by decide⟩ ⟨56264, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143011) = [(56262, 2), (56263, 2), (56264, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum845 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum846 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum847 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum845 (mem281 Elkies28.K28Z008.datum845 hm0) ⟨56262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum846 (mem281 Elkies28.K28Z008.datum846 hm1) ⟨56263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum847 (mem281 Elkies28.K28Z008.datum847 hm2) ⟨56264, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143011

namespace Row143012
local instance : Fact (Nat.Prime 698701) := ⟨Elkies28.K28Z008.datum848.prime⟩
noncomputable def split : SplitData 698701 where
  t0 := Elkies28.K28Z008.datum848.translatedRoot
  t1 := Elkies28.K28Z008.datum849.translatedRoot
  t2 := Elkies28.K28Z008.datum850.translatedRoot
  exponent := Elkies28.K28Z008.datum848.exponent
  root0 := Elkies28.K28Z008.datum848.root
  root1 := Elkies28.K28Z008.datum849.root
  root2 := Elkies28.K28Z008.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56265, by decide⟩ ⟨56266, by decide⟩ ⟨56267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143012) = [(56265, 2), (56266, 2), (56267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum848 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum849 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum850 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum848 (mem281 Elkies28.K28Z008.datum848 hm0) ⟨56265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum849 (mem281 Elkies28.K28Z008.datum849 hm1) ⟨56266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum850 (mem281 Elkies28.K28Z008.datum850 hm2) ⟨56267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143012

namespace Row143013
local instance : Fact (Nat.Prime 698821) := ⟨Elkies28.K28Z008.datum856.prime⟩
noncomputable def split : SplitData 698821 where
  t0 := Elkies28.K28Z008.datum856.translatedRoot
  t1 := Elkies28.K28Z008.datum857.translatedRoot
  t2 := Elkies28.K28Z008.datum858.translatedRoot
  exponent := Elkies28.K28Z008.datum856.exponent
  root0 := Elkies28.K28Z008.datum856.root
  root1 := Elkies28.K28Z008.datum857.root
  root2 := Elkies28.K28Z008.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56273, by decide⟩ ⟨56274, by decide⟩ ⟨56275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143013) = [(56273, 2), (56274, 2), (56275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum856 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum857 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum858 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum856 (mem281 Elkies28.K28Z008.datum856 hm0) ⟨56273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum857 (mem281 Elkies28.K28Z008.datum857 hm1) ⟨56274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum858 (mem281 Elkies28.K28Z008.datum858 hm2) ⟨56275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143013

namespace Row143014
local instance : Fact (Nat.Prime 698827) := ⟨Elkies28.K28Z008.datum859.prime⟩
noncomputable def split : SplitData 698827 where
  t0 := Elkies28.K28Z008.datum859.translatedRoot
  t1 := Elkies28.K28Z008.datum860.translatedRoot
  t2 := Elkies28.K28Z008.datum861.translatedRoot
  exponent := Elkies28.K28Z008.datum859.exponent
  root0 := Elkies28.K28Z008.datum859.root
  root1 := Elkies28.K28Z008.datum860.root
  root2 := Elkies28.K28Z008.datum861.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56276, by decide⟩ ⟨56277, by decide⟩ ⟨56278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143014) = [(56276, 2), (56277, 2), (56278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum859 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum860 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum861 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum859 (mem281 Elkies28.K28Z008.datum859 hm0) ⟨56276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum860 (mem281 Elkies28.K28Z008.datum860 hm1) ⟨56277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum861 (mem281 Elkies28.K28Z008.datum861 hm2) ⟨56278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143014

namespace Row143015
local instance : Fact (Nat.Prime 699001) := ⟨Elkies28.K28Z008.datum870.prime⟩
noncomputable def split : SplitData 699001 where
  t0 := Elkies28.K28Z008.datum870.translatedRoot
  t1 := Elkies28.K28Z008.datum871.translatedRoot
  t2 := Elkies28.K28Z008.datum872.translatedRoot
  exponent := Elkies28.K28Z008.datum870.exponent
  root0 := Elkies28.K28Z008.datum870.root
  root1 := Elkies28.K28Z008.datum871.root
  root2 := Elkies28.K28Z008.datum872.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56287, by decide⟩ ⟨56288, by decide⟩ ⟨56289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143015) = [(56287, 2), (56288, 2), (56289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum870 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum871 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum872 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum870 (mem281 Elkies28.K28Z008.datum870 hm0) ⟨56287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum871 (mem281 Elkies28.K28Z008.datum871 hm1) ⟨56288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum872 (mem281 Elkies28.K28Z008.datum872 hm2) ⟨56289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143015

namespace Row143016
local instance : Fact (Nat.Prime 699113) := ⟨Elkies28.K28Z008.datum877.prime⟩
noncomputable def split : SplitData 699113 where
  t0 := Elkies28.K28Z008.datum877.translatedRoot
  t1 := Elkies28.K28Z008.datum878.translatedRoot
  t2 := Elkies28.K28Z008.datum879.translatedRoot
  exponent := Elkies28.K28Z008.datum877.exponent
  root0 := Elkies28.K28Z008.datum877.root
  root1 := Elkies28.K28Z008.datum878.root
  root2 := Elkies28.K28Z008.datum879.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56294, by decide⟩ ⟨56295, by decide⟩ ⟨56296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143016) = [(56294, 2), (56295, 2), (56296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum877 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum878 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum879 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum877 (mem281 Elkies28.K28Z008.datum877 hm0) ⟨56294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum878 (mem281 Elkies28.K28Z008.datum878 hm1) ⟨56295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum879 (mem281 Elkies28.K28Z008.datum879 hm2) ⟨56296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143016

namespace Row143017
local instance : Fact (Nat.Prime 699217) := ⟨Elkies28.K28Z008.datum885.prime⟩
noncomputable def split : SplitData 699217 where
  t0 := Elkies28.K28Z008.datum885.translatedRoot
  t1 := Elkies28.K28Z008.datum886.translatedRoot
  t2 := Elkies28.K28Z008.datum887.translatedRoot
  exponent := Elkies28.K28Z008.datum885.exponent
  root0 := Elkies28.K28Z008.datum885.root
  root1 := Elkies28.K28Z008.datum886.root
  root2 := Elkies28.K28Z008.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56302, by decide⟩ ⟨56303, by decide⟩ ⟨56304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143017) = [(56302, 2), (56303, 2), (56304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum885 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum886 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum887 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum885 (mem281 Elkies28.K28Z008.datum885 hm0) ⟨56302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum886 (mem281 Elkies28.K28Z008.datum886 hm1) ⟨56303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum887 (mem281 Elkies28.K28Z008.datum887 hm2) ⟨56304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143017

namespace Row143018
local instance : Fact (Nat.Prime 699271) := ⟨Elkies28.K28Z008.datum888.prime⟩
noncomputable def split : SplitData 699271 where
  t0 := Elkies28.K28Z008.datum888.translatedRoot
  t1 := Elkies28.K28Z008.datum889.translatedRoot
  t2 := Elkies28.K28Z008.datum890.translatedRoot
  exponent := Elkies28.K28Z008.datum888.exponent
  root0 := Elkies28.K28Z008.datum888.root
  root1 := Elkies28.K28Z008.datum889.root
  root2 := Elkies28.K28Z008.datum890.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56305, by decide⟩ ⟨56306, by decide⟩ ⟨56307, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143018) = [(56305, 2), (56306, 2), (56307, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum888 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum889 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum890 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum888 (mem281 Elkies28.K28Z008.datum888 hm0) ⟨56305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum889 (mem281 Elkies28.K28Z008.datum889 hm1) ⟨56306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum890 (mem281 Elkies28.K28Z008.datum890 hm2) ⟨56307, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143018

namespace Row143019
local instance : Fact (Nat.Prime 699289) := ⟨Elkies28.K28Z008.datum892.prime⟩
noncomputable def split : SplitData 699289 where
  t0 := Elkies28.K28Z008.datum892.translatedRoot
  t1 := Elkies28.K28Z008.datum893.translatedRoot
  t2 := Elkies28.K28Z008.datum894.translatedRoot
  exponent := Elkies28.K28Z008.datum892.exponent
  root0 := Elkies28.K28Z008.datum892.root
  root1 := Elkies28.K28Z008.datum893.root
  root2 := Elkies28.K28Z008.datum894.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56309, by decide⟩ ⟨56310, by decide⟩ ⟨56311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143019) = [(56309, 2), (56310, 2), (56311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum892 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum893 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum894 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum892 (mem281 Elkies28.K28Z008.datum892 hm0) ⟨56309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum893 (mem281 Elkies28.K28Z008.datum893 hm1) ⟨56310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum894 (mem281 Elkies28.K28Z008.datum894 hm2) ⟨56311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143019

namespace Row143020
local instance : Fact (Nat.Prime 699299) := ⟨Elkies28.K28Z008.datum895.prime⟩
noncomputable def split : SplitData 699299 where
  t0 := Elkies28.K28Z008.datum895.translatedRoot
  t1 := Elkies28.K28Z008.datum896.translatedRoot
  t2 := Elkies28.K28Z008.datum897.translatedRoot
  exponent := Elkies28.K28Z008.datum895.exponent
  root0 := Elkies28.K28Z008.datum895.root
  root1 := Elkies28.K28Z008.datum896.root
  root2 := Elkies28.K28Z008.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56312, by decide⟩ ⟨56313, by decide⟩ ⟨56314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143020) = [(56312, 2), (56313, 2), (56314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum895 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum896 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum897 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum895 (mem281 Elkies28.K28Z008.datum895 hm0) ⟨56312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum896 (mem281 Elkies28.K28Z008.datum896 hm1) ⟨56313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum897 (mem281 Elkies28.K28Z008.datum897 hm2) ⟨56314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143020

namespace Row143021
local instance : Fact (Nat.Prime 699373) := ⟨Elkies28.K28Z008.datum902.prime⟩
noncomputable def split : SplitData 699373 where
  t0 := Elkies28.K28Z008.datum902.translatedRoot
  t1 := Elkies28.K28Z008.datum903.translatedRoot
  t2 := Elkies28.K28Z008.datum904.translatedRoot
  exponent := Elkies28.K28Z008.datum902.exponent
  root0 := Elkies28.K28Z008.datum902.root
  root1 := Elkies28.K28Z008.datum903.root
  root2 := Elkies28.K28Z008.datum904.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56319, by decide⟩ ⟨56320, by decide⟩ ⟨56321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143021) = [(56319, 2), (56320, 2), (56321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum902 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum903 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum904 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum902 (mem281 Elkies28.K28Z008.datum902 hm0) ⟨56319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum903 (mem281 Elkies28.K28Z008.datum903 hm1) ⟨56320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum904 (mem281 Elkies28.K28Z008.datum904 hm2) ⟨56321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143021

namespace Row143022
local instance : Fact (Nat.Prime 699401) := ⟨Elkies28.K28Z008.datum907.prime⟩
noncomputable def split : SplitData 699401 where
  t0 := Elkies28.K28Z008.datum907.translatedRoot
  t1 := Elkies28.K28Z008.datum908.translatedRoot
  t2 := Elkies28.K28Z008.datum909.translatedRoot
  exponent := Elkies28.K28Z008.datum907.exponent
  root0 := Elkies28.K28Z008.datum907.root
  root1 := Elkies28.K28Z008.datum908.root
  root2 := Elkies28.K28Z008.datum909.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56324, by decide⟩ ⟨56325, by decide⟩ ⟨56326, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143022) = [(56324, 2), (56325, 2), (56326, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum907 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum908 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum909 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum907 (mem281 Elkies28.K28Z008.datum907 hm0) ⟨56324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum908 (mem281 Elkies28.K28Z008.datum908 hm1) ⟨56325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum909 (mem281 Elkies28.K28Z008.datum909 hm2) ⟨56326, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143022

namespace Row143023
local instance : Fact (Nat.Prime 699427) := ⟨Elkies28.K28Z008.datum910.prime⟩
noncomputable def split : SplitData 699427 where
  t0 := Elkies28.K28Z008.datum910.translatedRoot
  t1 := Elkies28.K28Z008.datum911.translatedRoot
  t2 := Elkies28.K28Z008.datum912.translatedRoot
  exponent := Elkies28.K28Z008.datum910.exponent
  root0 := Elkies28.K28Z008.datum910.root
  root1 := Elkies28.K28Z008.datum911.root
  root2 := Elkies28.K28Z008.datum912.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56327, by decide⟩ ⟨56328, by decide⟩ ⟨56329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143023) = [(56327, 2), (56328, 2), (56329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum910 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum911 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum912 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum910 (mem281 Elkies28.K28Z008.datum910 hm0) ⟨56327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum911 (mem281 Elkies28.K28Z008.datum911 hm1) ⟨56328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum912 (mem281 Elkies28.K28Z008.datum912 hm2) ⟨56329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143023

namespace Row143024
local instance : Fact (Nat.Prime 699469) := ⟨Elkies28.K28Z008.datum915.prime⟩
noncomputable def split : SplitData 699469 where
  t0 := Elkies28.K28Z008.datum915.translatedRoot
  t1 := Elkies28.K28Z008.datum916.translatedRoot
  t2 := Elkies28.K28Z008.datum917.translatedRoot
  exponent := Elkies28.K28Z008.datum915.exponent
  root0 := Elkies28.K28Z008.datum915.root
  root1 := Elkies28.K28Z008.datum916.root
  root2 := Elkies28.K28Z008.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56332, by decide⟩ ⟨56333, by decide⟩ ⟨56334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143024) = [(56332, 2), (56333, 2), (56334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum915 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum916 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum917 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum915 (mem281 Elkies28.K28Z008.datum915 hm0) ⟨56332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum916 (mem281 Elkies28.K28Z008.datum916 hm1) ⟨56333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum917 (mem281 Elkies28.K28Z008.datum917 hm2) ⟨56334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143024

namespace Row143025
local instance : Fact (Nat.Prime 699493) := ⟨Elkies28.K28Z008.datum918.prime⟩
noncomputable def split : SplitData 699493 where
  t0 := Elkies28.K28Z008.datum918.translatedRoot
  t1 := Elkies28.K28Z008.datum919.translatedRoot
  t2 := Elkies28.K28Z008.datum920.translatedRoot
  exponent := Elkies28.K28Z008.datum918.exponent
  root0 := Elkies28.K28Z008.datum918.root
  root1 := Elkies28.K28Z008.datum919.root
  root2 := Elkies28.K28Z008.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56335, by decide⟩ ⟨56336, by decide⟩ ⟨56337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143025) = [(56335, 2), (56336, 2), (56337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum918 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum919 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum920 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum918 (mem281 Elkies28.K28Z008.datum918 hm0) ⟨56335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum919 (mem281 Elkies28.K28Z008.datum919 hm1) ⟨56336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum920 (mem281 Elkies28.K28Z008.datum920 hm2) ⟨56337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143025

namespace Row143026
local instance : Fact (Nat.Prime 699541) := ⟨Elkies28.K28Z008.datum923.prime⟩
noncomputable def split : SplitData 699541 where
  t0 := Elkies28.K28Z008.datum923.translatedRoot
  t1 := Elkies28.K28Z008.datum924.translatedRoot
  t2 := Elkies28.K28Z008.datum925.translatedRoot
  exponent := Elkies28.K28Z008.datum923.exponent
  root0 := Elkies28.K28Z008.datum923.root
  root1 := Elkies28.K28Z008.datum924.root
  root2 := Elkies28.K28Z008.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56340, by decide⟩ ⟨56341, by decide⟩ ⟨56342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143026) = [(56340, 2), (56341, 2), (56342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum923 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum924 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum925 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum923 (mem281 Elkies28.K28Z008.datum923 hm0) ⟨56340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum924 (mem281 Elkies28.K28Z008.datum924 hm1) ⟨56341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum925 (mem281 Elkies28.K28Z008.datum925 hm2) ⟨56342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143026

namespace Row143027
local instance : Fact (Nat.Prime 699617) := ⟨Elkies28.K28Z008.datum928.prime⟩
noncomputable def split : SplitData 699617 where
  t0 := Elkies28.K28Z008.datum928.translatedRoot
  t1 := Elkies28.K28Z008.datum929.translatedRoot
  t2 := Elkies28.K28Z008.datum930.translatedRoot
  exponent := Elkies28.K28Z008.datum928.exponent
  root0 := Elkies28.K28Z008.datum928.root
  root1 := Elkies28.K28Z008.datum929.root
  root2 := Elkies28.K28Z008.datum930.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56345, by decide⟩ ⟨56346, by decide⟩ ⟨56347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143027) = [(56345, 2), (56346, 2), (56347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum928 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum929 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum930 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum928 (mem281 Elkies28.K28Z008.datum928 hm0) ⟨56345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum929 (mem281 Elkies28.K28Z008.datum929 hm1) ⟨56346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum930 (mem281 Elkies28.K28Z008.datum930 hm2) ⟨56347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143027

namespace Row143028
local instance : Fact (Nat.Prime 699733) := ⟨Elkies28.K28Z008.datum933.prime⟩
noncomputable def split : SplitData 699733 where
  t0 := Elkies28.K28Z008.datum933.translatedRoot
  t1 := Elkies28.K28Z008.datum934.translatedRoot
  t2 := Elkies28.K28Z008.datum935.translatedRoot
  exponent := Elkies28.K28Z008.datum933.exponent
  root0 := Elkies28.K28Z008.datum933.root
  root1 := Elkies28.K28Z008.datum934.root
  root2 := Elkies28.K28Z008.datum935.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56350, by decide⟩ ⟨56351, by decide⟩ ⟨56352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143028) = [(56350, 2), (56351, 2), (56352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum933 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum934 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum935 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum933 (mem281 Elkies28.K28Z008.datum933 hm0) ⟨56350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum934 (mem281 Elkies28.K28Z008.datum934 hm1) ⟨56351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum935 (mem281 Elkies28.K28Z008.datum935 hm2) ⟨56352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143028

namespace Row143029
local instance : Fact (Nat.Prime 699931) := ⟨Elkies28.K28Z008.datum942.prime⟩
noncomputable def split : SplitData 699931 where
  t0 := Elkies28.K28Z008.datum942.translatedRoot
  t1 := Elkies28.K28Z008.datum943.translatedRoot
  t2 := Elkies28.K28Z008.datum944.translatedRoot
  exponent := Elkies28.K28Z008.datum942.exponent
  root0 := Elkies28.K28Z008.datum942.root
  root1 := Elkies28.K28Z008.datum943.root
  root2 := Elkies28.K28Z008.datum944.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56359, by decide⟩ ⟨56360, by decide⟩ ⟨56361, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143029) = [(56359, 2), (56360, 2), (56361, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum942 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum943 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum944 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum942 (mem281 Elkies28.K28Z008.datum942 hm0) ⟨56359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum943 (mem281 Elkies28.K28Z008.datum943 hm1) ⟨56360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum944 (mem281 Elkies28.K28Z008.datum944 hm2) ⟨56361, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143029

namespace Row143030
local instance : Fact (Nat.Prime 699961) := ⟨Elkies28.K28Z008.datum946.prime⟩
noncomputable def split : SplitData 699961 where
  t0 := Elkies28.K28Z008.datum946.translatedRoot
  t1 := Elkies28.K28Z008.datum947.translatedRoot
  t2 := Elkies28.K28Z008.datum948.translatedRoot
  exponent := Elkies28.K28Z008.datum946.exponent
  root0 := Elkies28.K28Z008.datum946.root
  root1 := Elkies28.K28Z008.datum947.root
  root2 := Elkies28.K28Z008.datum948.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56363, by decide⟩ ⟨56364, by decide⟩ ⟨56365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143030) = [(56363, 2), (56364, 2), (56365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum946 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum947 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum948 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum946 (mem281 Elkies28.K28Z008.datum946 hm0) ⟨56363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum947 (mem281 Elkies28.K28Z008.datum947 hm1) ⟨56364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum948 (mem281 Elkies28.K28Z008.datum948 hm2) ⟨56365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143030

namespace Row143031
local instance : Fact (Nat.Prime 699967) := ⟨Elkies28.K28Z008.datum949.prime⟩
noncomputable def split : SplitData 699967 where
  t0 := Elkies28.K28Z008.datum949.translatedRoot
  t1 := Elkies28.K28Z008.datum950.translatedRoot
  t2 := Elkies28.K28Z008.datum951.translatedRoot
  exponent := Elkies28.K28Z008.datum949.exponent
  root0 := Elkies28.K28Z008.datum949.root
  root1 := Elkies28.K28Z008.datum950.root
  root2 := Elkies28.K28Z008.datum951.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56366, by decide⟩ ⟨56367, by decide⟩ ⟨56368, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143031) = [(56366, 2), (56367, 2), (56368, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum949 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum950 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum951 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum949 (mem281 Elkies28.K28Z008.datum949 hm0) ⟨56366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum950 (mem281 Elkies28.K28Z008.datum950 hm1) ⟨56367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum951 (mem281 Elkies28.K28Z008.datum951 hm2) ⟨56368, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143031

namespace Row143032
local instance : Fact (Nat.Prime 700087) := ⟨Elkies28.K28Z008.datum956.prime⟩
noncomputable def split : SplitData 700087 where
  t0 := Elkies28.K28Z008.datum956.translatedRoot
  t1 := Elkies28.K28Z008.datum957.translatedRoot
  t2 := Elkies28.K28Z008.datum958.translatedRoot
  exponent := Elkies28.K28Z008.datum956.exponent
  root0 := Elkies28.K28Z008.datum956.root
  root1 := Elkies28.K28Z008.datum957.root
  root2 := Elkies28.K28Z008.datum958.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56373, by decide⟩ ⟨56374, by decide⟩ ⟨56375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143032) = [(56373, 2), (56374, 2), (56375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum956 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum957 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum958 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum956 (mem281 Elkies28.K28Z008.datum956 hm0) ⟨56373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum957 (mem281 Elkies28.K28Z008.datum957 hm1) ⟨56374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum958 (mem281 Elkies28.K28Z008.datum958 hm2) ⟨56375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143032

namespace Row143033
local instance : Fact (Nat.Prime 700223) := ⟨Elkies28.K28Z008.datum965.prime⟩
noncomputable def split : SplitData 700223 where
  t0 := Elkies28.K28Z008.datum965.translatedRoot
  t1 := Elkies28.K28Z008.datum966.translatedRoot
  t2 := Elkies28.K28Z008.datum967.translatedRoot
  exponent := Elkies28.K28Z008.datum965.exponent
  root0 := Elkies28.K28Z008.datum965.root
  root1 := Elkies28.K28Z008.datum966.root
  root2 := Elkies28.K28Z008.datum967.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56382, by decide⟩ ⟨56383, by decide⟩ ⟨56384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143033) = [(56382, 2), (56383, 2), (56384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum965 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum966 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum967 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum965 (mem281 Elkies28.K28Z008.datum965 hm0) ⟨56382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum966 (mem281 Elkies28.K28Z008.datum966 hm1) ⟨56383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum967 (mem281 Elkies28.K28Z008.datum967 hm2) ⟨56384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143033

namespace Row143034
local instance : Fact (Nat.Prime 700237) := ⟨Elkies28.K28Z008.datum968.prime⟩
noncomputable def split : SplitData 700237 where
  t0 := Elkies28.K28Z008.datum968.translatedRoot
  t1 := Elkies28.K28Z008.datum969.translatedRoot
  t2 := Elkies28.K28Z008.datum970.translatedRoot
  exponent := Elkies28.K28Z008.datum968.exponent
  root0 := Elkies28.K28Z008.datum968.root
  root1 := Elkies28.K28Z008.datum969.root
  root2 := Elkies28.K28Z008.datum970.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56385, by decide⟩ ⟨56386, by decide⟩ ⟨56387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143034) = [(56385, 2), (56386, 2), (56387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum968 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum969 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum970 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum968 (mem281 Elkies28.K28Z008.datum968 hm0) ⟨56385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum969 (mem281 Elkies28.K28Z008.datum969 hm1) ⟨56386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum970 (mem281 Elkies28.K28Z008.datum970 hm2) ⟨56387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143034

namespace Row143035
local instance : Fact (Nat.Prime 700241) := ⟨Elkies28.K28Z008.datum971.prime⟩
noncomputable def split : SplitData 700241 where
  t0 := Elkies28.K28Z008.datum971.translatedRoot
  t1 := Elkies28.K28Z008.datum972.translatedRoot
  t2 := Elkies28.K28Z008.datum973.translatedRoot
  exponent := Elkies28.K28Z008.datum971.exponent
  root0 := Elkies28.K28Z008.datum971.root
  root1 := Elkies28.K28Z008.datum972.root
  root2 := Elkies28.K28Z008.datum973.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56388, by decide⟩ ⟨56389, by decide⟩ ⟨56390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143035) = [(56388, 2), (56389, 2), (56390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum971 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum972 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum973 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum971 (mem281 Elkies28.K28Z008.datum971 hm0) ⟨56388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum972 (mem281 Elkies28.K28Z008.datum972 hm1) ⟨56389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum973 (mem281 Elkies28.K28Z008.datum973 hm2) ⟨56390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143035

namespace Row143036
local instance : Fact (Nat.Prime 700277) := ⟨Elkies28.K28Z008.datum974.prime⟩
noncomputable def split : SplitData 700277 where
  t0 := Elkies28.K28Z008.datum974.translatedRoot
  t1 := Elkies28.K28Z008.datum975.translatedRoot
  t2 := Elkies28.K28Z008.datum976.translatedRoot
  exponent := Elkies28.K28Z008.datum974.exponent
  root0 := Elkies28.K28Z008.datum974.root
  root1 := Elkies28.K28Z008.datum975.root
  root2 := Elkies28.K28Z008.datum976.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56391, by decide⟩ ⟨56392, by decide⟩ ⟨56393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143036) = [(56391, 2), (56392, 2), (56393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum974 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum975 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum976 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum974 (mem281 Elkies28.K28Z008.datum974 hm0) ⟨56391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum975 (mem281 Elkies28.K28Z008.datum975 hm1) ⟨56392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum976 (mem281 Elkies28.K28Z008.datum976 hm2) ⟨56393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143036

namespace Row143037
local instance : Fact (Nat.Prime 700387) := ⟨Elkies28.K28Z008.datum982.prime⟩
noncomputable def split : SplitData 700387 where
  t0 := Elkies28.K28Z008.datum982.translatedRoot
  t1 := Elkies28.K28Z008.datum983.translatedRoot
  t2 := Elkies28.K28Z008.datum984.translatedRoot
  exponent := Elkies28.K28Z008.datum982.exponent
  root0 := Elkies28.K28Z008.datum982.root
  root1 := Elkies28.K28Z008.datum983.root
  root2 := Elkies28.K28Z008.datum984.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56399, by decide⟩ ⟨56400, by decide⟩ ⟨56401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143037) = [(56399, 2), (56400, 2), (56401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum982 ∈ Elkies28.K28C281.rawData := by simp [Elkies28.K28C281.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum983 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum984 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum982 (mem281 Elkies28.K28Z008.datum982 hm0) ⟨56399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum983 (mem282 Elkies28.K28Z008.datum983 hm1) ⟨56400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum984 (mem282 Elkies28.K28Z008.datum984 hm2) ⟨56401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143037

namespace Row143038
local instance : Fact (Nat.Prime 700433) := ⟨Elkies28.K28Z008.datum986.prime⟩
noncomputable def split : SplitData 700433 where
  t0 := Elkies28.K28Z008.datum986.translatedRoot
  t1 := Elkies28.K28Z008.datum987.translatedRoot
  t2 := Elkies28.K28Z008.datum988.translatedRoot
  exponent := Elkies28.K28Z008.datum986.exponent
  root0 := Elkies28.K28Z008.datum986.root
  root1 := Elkies28.K28Z008.datum987.root
  root2 := Elkies28.K28Z008.datum988.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56403, by decide⟩ ⟨56404, by decide⟩ ⟨56405, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143038) = [(56403, 2), (56404, 2), (56405, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum986 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum987 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum988 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum986 (mem282 Elkies28.K28Z008.datum986 hm0) ⟨56403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum987 (mem282 Elkies28.K28Z008.datum987 hm1) ⟨56404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum988 (mem282 Elkies28.K28Z008.datum988 hm2) ⟨56405, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143038

namespace Row143039
local instance : Fact (Nat.Prime 700571) := ⟨Elkies28.K28Z008.datum991.prime⟩
noncomputable def split : SplitData 700571 where
  t0 := Elkies28.K28Z008.datum991.translatedRoot
  t1 := Elkies28.K28Z008.datum992.translatedRoot
  t2 := Elkies28.K28Z008.datum993.translatedRoot
  exponent := Elkies28.K28Z008.datum991.exponent
  root0 := Elkies28.K28Z008.datum991.root
  root1 := Elkies28.K28Z008.datum992.root
  root2 := Elkies28.K28Z008.datum993.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56408, by decide⟩ ⟨56409, by decide⟩ ⟨56410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143039) = [(56408, 2), (56409, 2), (56410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum991 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum992 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum993 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum991 (mem282 Elkies28.K28Z008.datum991 hm0) ⟨56408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum992 (mem282 Elkies28.K28Z008.datum992 hm1) ⟨56409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum993 (mem282 Elkies28.K28Z008.datum993 hm2) ⟨56410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143039

namespace Row143040
local instance : Fact (Nat.Prime 700639) := ⟨Elkies28.K28Z008.datum996.prime⟩
noncomputable def split : SplitData 700639 where
  t0 := Elkies28.K28Z008.datum996.translatedRoot
  t1 := Elkies28.K28Z008.datum997.translatedRoot
  t2 := Elkies28.K28Z008.datum998.translatedRoot
  exponent := Elkies28.K28Z008.datum996.exponent
  root0 := Elkies28.K28Z008.datum996.root
  root1 := Elkies28.K28Z008.datum997.root
  root2 := Elkies28.K28Z008.datum998.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56413, by decide⟩ ⟨56414, by decide⟩ ⟨56415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143040) = [(56413, 2), (56414, 2), (56415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum996 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum997 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z008.datum998 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z008.datum996 (mem282 Elkies28.K28Z008.datum996 hm0) ⟨56413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum997 (mem282 Elkies28.K28Z008.datum997 hm1) ⟨56414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z008.datum998 (mem282 Elkies28.K28Z008.datum998 hm2) ⟨56415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143040

namespace Row143041
local instance : Fact (Nat.Prime 700759) := ⟨Elkies28.K28Z009.datum001.prime⟩
noncomputable def split : SplitData 700759 where
  t0 := Elkies28.K28Z009.datum001.translatedRoot
  t1 := Elkies28.K28Z009.datum002.translatedRoot
  t2 := Elkies28.K28Z009.datum003.translatedRoot
  exponent := Elkies28.K28Z009.datum001.exponent
  root0 := Elkies28.K28Z009.datum001.root
  root1 := Elkies28.K28Z009.datum002.root
  root2 := Elkies28.K28Z009.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56418, by decide⟩ ⟨56419, by decide⟩ ⟨56420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143041) = [(56418, 2), (56419, 2), (56420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum001 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum002 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum003 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum001 (mem282 Elkies28.K28Z009.datum001 hm0) ⟨56418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum002 (mem282 Elkies28.K28Z009.datum002 hm1) ⟨56419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum003 (mem282 Elkies28.K28Z009.datum003 hm2) ⟨56420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143041

namespace Row143042
local instance : Fact (Nat.Prime 700789) := ⟨Elkies28.K28Z009.datum005.prime⟩
noncomputable def split : SplitData 700789 where
  t0 := Elkies28.K28Z009.datum005.translatedRoot
  t1 := Elkies28.K28Z009.datum006.translatedRoot
  t2 := Elkies28.K28Z009.datum007.translatedRoot
  exponent := Elkies28.K28Z009.datum005.exponent
  root0 := Elkies28.K28Z009.datum005.root
  root1 := Elkies28.K28Z009.datum006.root
  root2 := Elkies28.K28Z009.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56422, by decide⟩ ⟨56423, by decide⟩ ⟨56424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143042) = [(56422, 2), (56423, 2), (56424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum005 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum006 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum007 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum005 (mem282 Elkies28.K28Z009.datum005 hm0) ⟨56422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum006 (mem282 Elkies28.K28Z009.datum006 hm1) ⟨56423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum007 (mem282 Elkies28.K28Z009.datum007 hm2) ⟨56424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143042

namespace Row143043
local instance : Fact (Nat.Prime 701117) := ⟨Elkies28.K28Z009.datum021.prime⟩
noncomputable def split : SplitData 701117 where
  t0 := Elkies28.K28Z009.datum021.translatedRoot
  t1 := Elkies28.K28Z009.datum022.translatedRoot
  t2 := Elkies28.K28Z009.datum023.translatedRoot
  exponent := Elkies28.K28Z009.datum021.exponent
  root0 := Elkies28.K28Z009.datum021.root
  root1 := Elkies28.K28Z009.datum022.root
  root2 := Elkies28.K28Z009.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56438, by decide⟩ ⟨56439, by decide⟩ ⟨56440, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143043) = [(56438, 2), (56439, 2), (56440, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum021 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum022 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum023 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum021 (mem282 Elkies28.K28Z009.datum021 hm0) ⟨56438, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum022 (mem282 Elkies28.K28Z009.datum022 hm1) ⟨56439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum023 (mem282 Elkies28.K28Z009.datum023 hm2) ⟨56440, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143043

namespace Row143044
local instance : Fact (Nat.Prime 701209) := ⟨Elkies28.K28Z009.datum026.prime⟩
noncomputable def split : SplitData 701209 where
  t0 := Elkies28.K28Z009.datum026.translatedRoot
  t1 := Elkies28.K28Z009.datum027.translatedRoot
  t2 := Elkies28.K28Z009.datum028.translatedRoot
  exponent := Elkies28.K28Z009.datum026.exponent
  root0 := Elkies28.K28Z009.datum026.root
  root1 := Elkies28.K28Z009.datum027.root
  root2 := Elkies28.K28Z009.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56443, by decide⟩ ⟨56444, by decide⟩ ⟨56445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143044) = [(56443, 2), (56444, 2), (56445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum026 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum027 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum028 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum026 (mem282 Elkies28.K28Z009.datum026 hm0) ⟨56443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum027 (mem282 Elkies28.K28Z009.datum027 hm1) ⟨56444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum028 (mem282 Elkies28.K28Z009.datum028 hm2) ⟨56445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143044

namespace Row143045
local instance : Fact (Nat.Prime 701329) := ⟨Elkies28.K28Z009.datum035.prime⟩
noncomputable def split : SplitData 701329 where
  t0 := Elkies28.K28Z009.datum035.translatedRoot
  t1 := Elkies28.K28Z009.datum036.translatedRoot
  t2 := Elkies28.K28Z009.datum037.translatedRoot
  exponent := Elkies28.K28Z009.datum035.exponent
  root0 := Elkies28.K28Z009.datum035.root
  root1 := Elkies28.K28Z009.datum036.root
  root2 := Elkies28.K28Z009.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56452, by decide⟩ ⟨56453, by decide⟩ ⟨56454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143045) = [(56452, 2), (56453, 2), (56454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum035 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum036 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum037 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum035 (mem282 Elkies28.K28Z009.datum035 hm0) ⟨56452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum036 (mem282 Elkies28.K28Z009.datum036 hm1) ⟨56453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum037 (mem282 Elkies28.K28Z009.datum037 hm2) ⟨56454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143045

namespace Row143046
local instance : Fact (Nat.Prime 701377) := ⟨Elkies28.K28Z009.datum040.prime⟩
noncomputable def split : SplitData 701377 where
  t0 := Elkies28.K28Z009.datum040.translatedRoot
  t1 := Elkies28.K28Z009.datum041.translatedRoot
  t2 := Elkies28.K28Z009.datum042.translatedRoot
  exponent := Elkies28.K28Z009.datum040.exponent
  root0 := Elkies28.K28Z009.datum040.root
  root1 := Elkies28.K28Z009.datum041.root
  root2 := Elkies28.K28Z009.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56457, by decide⟩ ⟨56458, by decide⟩ ⟨56459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143046) = [(56457, 2), (56458, 2), (56459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum040 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum041 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum042 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum040 (mem282 Elkies28.K28Z009.datum040 hm0) ⟨56457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum041 (mem282 Elkies28.K28Z009.datum041 hm1) ⟨56458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum042 (mem282 Elkies28.K28Z009.datum042 hm2) ⟨56459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143046

namespace Row143047
local instance : Fact (Nat.Prime 701383) := ⟨Elkies28.K28Z009.datum043.prime⟩
noncomputable def split : SplitData 701383 where
  t0 := Elkies28.K28Z009.datum043.translatedRoot
  t1 := Elkies28.K28Z009.datum044.translatedRoot
  t2 := Elkies28.K28Z009.datum045.translatedRoot
  exponent := Elkies28.K28Z009.datum043.exponent
  root0 := Elkies28.K28Z009.datum043.root
  root1 := Elkies28.K28Z009.datum044.root
  root2 := Elkies28.K28Z009.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨56460, by decide⟩ ⟨56461, by decide⟩ ⟨56462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143047) = [(56460, 2), (56461, 2), (56462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum043 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum044 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum045 ∈ Elkies28.K28C282.rawData := by simp [Elkies28.K28C282.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum043 (mem282 Elkies28.K28Z009.datum043 hm0) ⟨56460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum044 (mem282 Elkies28.K28Z009.datum044 hm1) ⟨56461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum045 (mem282 Elkies28.K28Z009.datum045 hm2) ⟨56462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143047

def part000 : List (Fin 149155) := [rowFin 142948, rowFin 142949, rowFin 142950, rowFin 142951, rowFin 142952, rowFin 142953, rowFin 142954, rowFin 142955, rowFin 142956, rowFin 142957]

def part001 : List (Fin 149155) := [rowFin 142958, rowFin 142959, rowFin 142960, rowFin 142961, rowFin 142962, rowFin 142963, rowFin 142964, rowFin 142965, rowFin 142966, rowFin 142967]

def part002 : List (Fin 149155) := [rowFin 142968, rowFin 142969, rowFin 142970, rowFin 142971, rowFin 142972, rowFin 142973, rowFin 142974, rowFin 142975, rowFin 142976, rowFin 142977]

def part003 : List (Fin 149155) := [rowFin 142978, rowFin 142979, rowFin 142980, rowFin 142981, rowFin 142982, rowFin 142983, rowFin 142984, rowFin 142985, rowFin 142986, rowFin 142987]

def part004 : List (Fin 149155) := [rowFin 142988, rowFin 142989, rowFin 142990, rowFin 142991, rowFin 142992, rowFin 142993, rowFin 142994, rowFin 142995, rowFin 142996, rowFin 142997]

def part005 : List (Fin 149155) := [rowFin 142998, rowFin 142999, rowFin 143000, rowFin 143001, rowFin 143002, rowFin 143003, rowFin 143004, rowFin 143005, rowFin 143006, rowFin 143007]

def part006 : List (Fin 149155) := [rowFin 143008, rowFin 143009, rowFin 143010, rowFin 143011, rowFin 143012, rowFin 143013, rowFin 143014, rowFin 143015, rowFin 143016, rowFin 143017]

def part007 : List (Fin 149155) := [rowFin 143018, rowFin 143019, rowFin 143020, rowFin 143021, rowFin 143022, rowFin 143023, rowFin 143024, rowFin 143025, rowFin 143026, rowFin 143027]

def part008 : List (Fin 149155) := [rowFin 143028, rowFin 143029, rowFin 143030, rowFin 143031, rowFin 143032, rowFin 143033, rowFin 143034, rowFin 143035, rowFin 143036, rowFin 143037]

def part009 : List (Fin 149155) := [rowFin 143038, rowFin 143039, rowFin 143040, rowFin 143041, rowFin 143042, rowFin 143043, rowFin 143044, rowFin 143045, rowFin 143046, rowFin 143047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142948.done (And.intro Row142949.done (And.intro Row142950.done (And.intro Row142951.done (And.intro Row142952.done (And.intro Row142953.done (And.intro Row142954.done (And.intro Row142955.done (And.intro Row142956.done (Row142957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142958.done (And.intro Row142959.done (And.intro Row142960.done (And.intro Row142961.done (And.intro Row142962.done (And.intro Row142963.done (And.intro Row142964.done (And.intro Row142965.done (And.intro Row142966.done (Row142967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142968.done (And.intro Row142969.done (And.intro Row142970.done (And.intro Row142971.done (And.intro Row142972.done (And.intro Row142973.done (And.intro Row142974.done (And.intro Row142975.done (And.intro Row142976.done (Row142977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142978.done (And.intro Row142979.done (And.intro Row142980.done (And.intro Row142981.done (And.intro Row142982.done (And.intro Row142983.done (And.intro Row142984.done (And.intro Row142985.done (And.intro Row142986.done (Row142987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142988.done (And.intro Row142989.done (And.intro Row142990.done (And.intro Row142991.done (And.intro Row142992.done (And.intro Row142993.done (And.intro Row142994.done (And.intro Row142995.done (And.intro Row142996.done (Row142997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142998.done (And.intro Row142999.done (And.intro Row143000.done (And.intro Row143001.done (And.intro Row143002.done (And.intro Row143003.done (And.intro Row143004.done (And.intro Row143005.done (And.intro Row143006.done (Row143007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143008.done (And.intro Row143009.done (And.intro Row143010.done (And.intro Row143011.done (And.intro Row143012.done (And.intro Row143013.done (And.intro Row143014.done (And.intro Row143015.done (And.intro Row143016.done (Row143017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143018.done (And.intro Row143019.done (And.intro Row143020.done (And.intro Row143021.done (And.intro Row143022.done (And.intro Row143023.done (And.intro Row143024.done (And.intro Row143025.done (And.intro Row143026.done (Row143027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143028.done (And.intro Row143029.done (And.intro Row143030.done (And.intro Row143031.done (And.intro Row143032.done (And.intro Row143033.done (And.intro Row143034.done (And.intro Row143035.done (And.intro Row143036.done (Row143037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143038.done (And.intro Row143039.done (And.intro Row143040.done (And.intro Row143041.done (And.intro Row143042.done (And.intro Row143043.done (And.intro Row143044.done (And.intro Row143045.done (And.intro Row143046.done (Row143047.done)))))))))

theorem proofsThrough001 : (part000 ++ part001).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofs000, proofs001⟩

theorem proofsThrough002 : (part000 ++ part001 ++ part002).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough001, proofs002⟩

theorem proofsThrough003 : (part000 ++ part001 ++ part002 ++ part003).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough002, proofs003⟩

theorem proofsThrough004 : (part000 ++ part001 ++ part002 ++ part003 ++ part004).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough003, proofs004⟩

theorem proofsThrough005 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough004, proofs005⟩

theorem proofsThrough006 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough005, proofs006⟩

theorem proofsThrough007 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough006, proofs007⟩

theorem proofsThrough008 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough007, proofs008⟩

theorem proofsThrough009 : (part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009).Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough008, proofs009⟩

theorem proofs : indices.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) :=
  List.forall_append.mpr ⟨proofsThrough009, (by simp)⟩

theorem done {i : Fin 149155} (hi : i ∈ indices) :
    ordinaryPi (FullData.A.row i) = 0 :=
  (List.forall_iff_forall_mem.mp proofs) i hi


end
end Elkies28.ScalarShards.G094
