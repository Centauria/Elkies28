import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R069
import roots.K28R070
import roots.K28R071
import roots.K28R072

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G024
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem069 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C069.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem070 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C070.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem071 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C071.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N008.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem072 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C072.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N009.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))))

namespace Row135948
local instance : Fact (Nat.Prime 149767) := ⟨Elkies28.K28R069.datum065.prime⟩
noncomputable def split : SplitData 149767 where
  t0 := Elkies28.K28R069.datum065.translatedRoot
  t1 := Elkies28.K28R069.datum066.translatedRoot
  t2 := Elkies28.K28R069.datum067.translatedRoot
  exponent := Elkies28.K28R069.datum065.exponent
  root0 := Elkies28.K28R069.datum065.root
  root1 := Elkies28.K28R069.datum066.root
  root2 := Elkies28.K28R069.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13882, by decide⟩ ⟨13883, by decide⟩ ⟨13884, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135948) = [(13882, 2), (13883, 2), (13884, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum065 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum066 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum067 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum065 (mem069 Elkies28.K28R069.datum065 hm0) ⟨13882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum066 (mem069 Elkies28.K28R069.datum066 hm1) ⟨13883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum067 (mem069 Elkies28.K28R069.datum067 hm2) ⟨13884, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135948

namespace Row135949
local instance : Fact (Nat.Prime 149771) := ⟨Elkies28.K28R069.datum068.prime⟩
noncomputable def split : SplitData 149771 where
  t0 := Elkies28.K28R069.datum068.translatedRoot
  t1 := Elkies28.K28R069.datum069.translatedRoot
  t2 := Elkies28.K28R069.datum070.translatedRoot
  exponent := Elkies28.K28R069.datum068.exponent
  root0 := Elkies28.K28R069.datum068.root
  root1 := Elkies28.K28R069.datum069.root
  root2 := Elkies28.K28R069.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13885, by decide⟩ ⟨13886, by decide⟩ ⟨13887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135949) = [(13885, 2), (13886, 2), (13887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum068 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum069 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum070 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum068 (mem069 Elkies28.K28R069.datum068 hm0) ⟨13885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum069 (mem069 Elkies28.K28R069.datum069 hm1) ⟨13886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum070 (mem069 Elkies28.K28R069.datum070 hm2) ⟨13887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135949

namespace Row135950
local instance : Fact (Nat.Prime 149861) := ⟨Elkies28.K28R069.datum076.prime⟩
noncomputable def split : SplitData 149861 where
  t0 := Elkies28.K28R069.datum076.translatedRoot
  t1 := Elkies28.K28R069.datum077.translatedRoot
  t2 := Elkies28.K28R069.datum078.translatedRoot
  exponent := Elkies28.K28R069.datum076.exponent
  root0 := Elkies28.K28R069.datum076.root
  root1 := Elkies28.K28R069.datum077.root
  root2 := Elkies28.K28R069.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13893, by decide⟩ ⟨13894, by decide⟩ ⟨13895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135950) = [(13893, 2), (13894, 2), (13895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum076 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum077 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum078 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum076 (mem069 Elkies28.K28R069.datum076 hm0) ⟨13893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum077 (mem069 Elkies28.K28R069.datum077 hm1) ⟨13894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum078 (mem069 Elkies28.K28R069.datum078 hm2) ⟨13895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135950

namespace Row135951
local instance : Fact (Nat.Prime 149899) := ⟨Elkies28.K28R069.datum082.prime⟩
noncomputable def split : SplitData 149899 where
  t0 := Elkies28.K28R069.datum082.translatedRoot
  t1 := Elkies28.K28R069.datum083.translatedRoot
  t2 := Elkies28.K28R069.datum084.translatedRoot
  exponent := Elkies28.K28R069.datum082.exponent
  root0 := Elkies28.K28R069.datum082.root
  root1 := Elkies28.K28R069.datum083.root
  root2 := Elkies28.K28R069.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13899, by decide⟩ ⟨13900, by decide⟩ ⟨13901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135951) = [(13899, 2), (13900, 2), (13901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum082 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum083 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum084 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum082 (mem069 Elkies28.K28R069.datum082 hm0) ⟨13899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum083 (mem069 Elkies28.K28R069.datum083 hm1) ⟨13900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum084 (mem069 Elkies28.K28R069.datum084 hm2) ⟨13901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135951

namespace Row135952
local instance : Fact (Nat.Prime 149939) := ⟨Elkies28.K28R069.datum088.prime⟩
noncomputable def split : SplitData 149939 where
  t0 := Elkies28.K28R069.datum088.translatedRoot
  t1 := Elkies28.K28R069.datum089.translatedRoot
  t2 := Elkies28.K28R069.datum090.translatedRoot
  exponent := Elkies28.K28R069.datum088.exponent
  root0 := Elkies28.K28R069.datum088.root
  root1 := Elkies28.K28R069.datum089.root
  root2 := Elkies28.K28R069.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13905, by decide⟩ ⟨13906, by decide⟩ ⟨13907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135952) = [(13905, 2), (13906, 2), (13907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum088 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum089 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum090 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum088 (mem069 Elkies28.K28R069.datum088 hm0) ⟨13905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum089 (mem069 Elkies28.K28R069.datum089 hm1) ⟨13906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum090 (mem069 Elkies28.K28R069.datum090 hm2) ⟨13907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135952

namespace Row135953
local instance : Fact (Nat.Prime 150151) := ⟨Elkies28.K28R069.datum100.prime⟩
noncomputable def split : SplitData 150151 where
  t0 := Elkies28.K28R069.datum100.translatedRoot
  t1 := Elkies28.K28R069.datum101.translatedRoot
  t2 := Elkies28.K28R069.datum102.translatedRoot
  exponent := Elkies28.K28R069.datum100.exponent
  root0 := Elkies28.K28R069.datum100.root
  root1 := Elkies28.K28R069.datum101.root
  root2 := Elkies28.K28R069.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13917, by decide⟩ ⟨13918, by decide⟩ ⟨13919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135953) = [(13917, 2), (13918, 2), (13919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum100 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum101 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum102 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum100 (mem069 Elkies28.K28R069.datum100 hm0) ⟨13917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum101 (mem069 Elkies28.K28R069.datum101 hm1) ⟨13918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum102 (mem069 Elkies28.K28R069.datum102 hm2) ⟨13919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135953

namespace Row135954
local instance : Fact (Nat.Prime 150169) := ⟨Elkies28.K28R069.datum103.prime⟩
noncomputable def split : SplitData 150169 where
  t0 := Elkies28.K28R069.datum103.translatedRoot
  t1 := Elkies28.K28R069.datum104.translatedRoot
  t2 := Elkies28.K28R069.datum105.translatedRoot
  exponent := Elkies28.K28R069.datum103.exponent
  root0 := Elkies28.K28R069.datum103.root
  root1 := Elkies28.K28R069.datum104.root
  root2 := Elkies28.K28R069.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13920, by decide⟩ ⟨13921, by decide⟩ ⟨13922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135954) = [(13920, 2), (13921, 2), (13922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum103 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum104 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum105 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum103 (mem069 Elkies28.K28R069.datum103 hm0) ⟨13920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum104 (mem069 Elkies28.K28R069.datum104 hm1) ⟨13921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum105 (mem069 Elkies28.K28R069.datum105 hm2) ⟨13922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135954

namespace Row135955
local instance : Fact (Nat.Prime 150197) := ⟨Elkies28.K28R069.datum107.prime⟩
noncomputable def split : SplitData 150197 where
  t0 := Elkies28.K28R069.datum107.translatedRoot
  t1 := Elkies28.K28R069.datum108.translatedRoot
  t2 := Elkies28.K28R069.datum109.translatedRoot
  exponent := Elkies28.K28R069.datum107.exponent
  root0 := Elkies28.K28R069.datum107.root
  root1 := Elkies28.K28R069.datum108.root
  root2 := Elkies28.K28R069.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13924, by decide⟩ ⟨13925, by decide⟩ ⟨13926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135955) = [(13924, 2), (13925, 2), (13926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum107 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum108 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum109 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum107 (mem069 Elkies28.K28R069.datum107 hm0) ⟨13924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum108 (mem069 Elkies28.K28R069.datum108 hm1) ⟨13925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum109 (mem069 Elkies28.K28R069.datum109 hm2) ⟨13926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135955

namespace Row135956
local instance : Fact (Nat.Prime 150223) := ⟨Elkies28.K28R069.datum115.prime⟩
noncomputable def split : SplitData 150223 where
  t0 := Elkies28.K28R069.datum115.translatedRoot
  t1 := Elkies28.K28R069.datum116.translatedRoot
  t2 := Elkies28.K28R069.datum117.translatedRoot
  exponent := Elkies28.K28R069.datum115.exponent
  root0 := Elkies28.K28R069.datum115.root
  root1 := Elkies28.K28R069.datum116.root
  root2 := Elkies28.K28R069.datum117.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13932, by decide⟩ ⟨13933, by decide⟩ ⟨13934, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135956) = [(13932, 2), (13933, 2), (13934, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum115 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum116 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum117 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum115 (mem069 Elkies28.K28R069.datum115 hm0) ⟨13932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum116 (mem069 Elkies28.K28R069.datum116 hm1) ⟨13933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum117 (mem069 Elkies28.K28R069.datum117 hm2) ⟨13934, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135956

namespace Row135957
local instance : Fact (Nat.Prime 150377) := ⟨Elkies28.K28R069.datum122.prime⟩
noncomputable def split : SplitData 150377 where
  t0 := Elkies28.K28R069.datum122.translatedRoot
  t1 := Elkies28.K28R069.datum123.translatedRoot
  t2 := Elkies28.K28R069.datum124.translatedRoot
  exponent := Elkies28.K28R069.datum122.exponent
  root0 := Elkies28.K28R069.datum122.root
  root1 := Elkies28.K28R069.datum123.root
  root2 := Elkies28.K28R069.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13939, by decide⟩ ⟨13940, by decide⟩ ⟨13941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135957) = [(13939, 2), (13940, 2), (13941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum122 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum123 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum124 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum122 (mem069 Elkies28.K28R069.datum122 hm0) ⟨13939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum123 (mem069 Elkies28.K28R069.datum123 hm1) ⟨13940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum124 (mem069 Elkies28.K28R069.datum124 hm2) ⟨13941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135957

namespace Row135958
local instance : Fact (Nat.Prime 150583) := ⟨Elkies28.K28R069.datum134.prime⟩
noncomputable def split : SplitData 150583 where
  t0 := Elkies28.K28R069.datum134.translatedRoot
  t1 := Elkies28.K28R069.datum135.translatedRoot
  t2 := Elkies28.K28R069.datum136.translatedRoot
  exponent := Elkies28.K28R069.datum134.exponent
  root0 := Elkies28.K28R069.datum134.root
  root1 := Elkies28.K28R069.datum135.root
  root2 := Elkies28.K28R069.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13951, by decide⟩ ⟨13952, by decide⟩ ⟨13953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135958) = [(13951, 2), (13952, 2), (13953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum134 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum135 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum136 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum134 (mem069 Elkies28.K28R069.datum134 hm0) ⟨13951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum135 (mem069 Elkies28.K28R069.datum135 hm1) ⟨13952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum136 (mem069 Elkies28.K28R069.datum136 hm2) ⟨13953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135958

namespace Row135959
local instance : Fact (Nat.Prime 150587) := ⟨Elkies28.K28R069.datum137.prime⟩
noncomputable def split : SplitData 150587 where
  t0 := Elkies28.K28R069.datum137.translatedRoot
  t1 := Elkies28.K28R069.datum138.translatedRoot
  t2 := Elkies28.K28R069.datum139.translatedRoot
  exponent := Elkies28.K28R069.datum137.exponent
  root0 := Elkies28.K28R069.datum137.root
  root1 := Elkies28.K28R069.datum138.root
  root2 := Elkies28.K28R069.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13954, by decide⟩ ⟨13955, by decide⟩ ⟨13956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135959) = [(13954, 2), (13955, 2), (13956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum137 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum138 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum139 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum137 (mem069 Elkies28.K28R069.datum137 hm0) ⟨13954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum138 (mem069 Elkies28.K28R069.datum138 hm1) ⟨13955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum139 (mem069 Elkies28.K28R069.datum139 hm2) ⟨13956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135959

namespace Row135960
local instance : Fact (Nat.Prime 150617) := ⟨Elkies28.K28R069.datum141.prime⟩
noncomputable def split : SplitData 150617 where
  t0 := Elkies28.K28R069.datum141.translatedRoot
  t1 := Elkies28.K28R069.datum142.translatedRoot
  t2 := Elkies28.K28R069.datum143.translatedRoot
  exponent := Elkies28.K28R069.datum141.exponent
  root0 := Elkies28.K28R069.datum141.root
  root1 := Elkies28.K28R069.datum142.root
  root2 := Elkies28.K28R069.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13958, by decide⟩ ⟨13959, by decide⟩ ⟨13960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135960) = [(13958, 2), (13959, 2), (13960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum141 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum142 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum143 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum141 (mem069 Elkies28.K28R069.datum141 hm0) ⟨13958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum142 (mem069 Elkies28.K28R069.datum142 hm1) ⟨13959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum143 (mem069 Elkies28.K28R069.datum143 hm2) ⟨13960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135960

namespace Row135961
local instance : Fact (Nat.Prime 150869) := ⟨Elkies28.K28R069.datum148.prime⟩
noncomputable def split : SplitData 150869 where
  t0 := Elkies28.K28R069.datum148.translatedRoot
  t1 := Elkies28.K28R069.datum149.translatedRoot
  t2 := Elkies28.K28R069.datum150.translatedRoot
  exponent := Elkies28.K28R069.datum148.exponent
  root0 := Elkies28.K28R069.datum148.root
  root1 := Elkies28.K28R069.datum149.root
  root2 := Elkies28.K28R069.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13965, by decide⟩ ⟨13966, by decide⟩ ⟨13967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135961) = [(13965, 2), (13966, 2), (13967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum148 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum149 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum150 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum148 (mem069 Elkies28.K28R069.datum148 hm0) ⟨13965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum149 (mem069 Elkies28.K28R069.datum149 hm1) ⟨13966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum150 (mem069 Elkies28.K28R069.datum150 hm2) ⟨13967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135961

namespace Row135962
local instance : Fact (Nat.Prime 150901) := ⟨Elkies28.K28R069.datum153.prime⟩
noncomputable def split : SplitData 150901 where
  t0 := Elkies28.K28R069.datum153.translatedRoot
  t1 := Elkies28.K28R069.datum154.translatedRoot
  t2 := Elkies28.K28R069.datum155.translatedRoot
  exponent := Elkies28.K28R069.datum153.exponent
  root0 := Elkies28.K28R069.datum153.root
  root1 := Elkies28.K28R069.datum154.root
  root2 := Elkies28.K28R069.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13970, by decide⟩ ⟨13971, by decide⟩ ⟨13972, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135962) = [(13970, 2), (13971, 2), (13972, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum153 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum154 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum155 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum153 (mem069 Elkies28.K28R069.datum153 hm0) ⟨13970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum154 (mem069 Elkies28.K28R069.datum154 hm1) ⟨13971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum155 (mem069 Elkies28.K28R069.datum155 hm2) ⟨13972, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135962

namespace Row135963
local instance : Fact (Nat.Prime 150907) := ⟨Elkies28.K28R069.datum156.prime⟩
noncomputable def split : SplitData 150907 where
  t0 := Elkies28.K28R069.datum156.translatedRoot
  t1 := Elkies28.K28R069.datum157.translatedRoot
  t2 := Elkies28.K28R069.datum158.translatedRoot
  exponent := Elkies28.K28R069.datum156.exponent
  root0 := Elkies28.K28R069.datum156.root
  root1 := Elkies28.K28R069.datum157.root
  root2 := Elkies28.K28R069.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13973, by decide⟩ ⟨13974, by decide⟩ ⟨13975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135963) = [(13973, 2), (13974, 2), (13975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum156 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum157 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum158 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum156 (mem069 Elkies28.K28R069.datum156 hm0) ⟨13973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum157 (mem069 Elkies28.K28R069.datum157 hm1) ⟨13974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum158 (mem069 Elkies28.K28R069.datum158 hm2) ⟨13975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135963

namespace Row135964
local instance : Fact (Nat.Prime 150959) := ⟨Elkies28.K28R069.datum160.prime⟩
noncomputable def split : SplitData 150959 where
  t0 := Elkies28.K28R069.datum160.translatedRoot
  t1 := Elkies28.K28R069.datum161.translatedRoot
  t2 := Elkies28.K28R069.datum162.translatedRoot
  exponent := Elkies28.K28R069.datum160.exponent
  root0 := Elkies28.K28R069.datum160.root
  root1 := Elkies28.K28R069.datum161.root
  root2 := Elkies28.K28R069.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13977, by decide⟩ ⟨13978, by decide⟩ ⟨13979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135964) = [(13977, 2), (13978, 2), (13979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum160 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum161 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum162 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum160 (mem069 Elkies28.K28R069.datum160 hm0) ⟨13977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum161 (mem069 Elkies28.K28R069.datum161 hm1) ⟨13978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum162 (mem069 Elkies28.K28R069.datum162 hm2) ⟨13979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135964

namespace Row135965
local instance : Fact (Nat.Prime 150961) := ⟨Elkies28.K28R069.datum163.prime⟩
noncomputable def split : SplitData 150961 where
  t0 := Elkies28.K28R069.datum163.translatedRoot
  t1 := Elkies28.K28R069.datum164.translatedRoot
  t2 := Elkies28.K28R069.datum165.translatedRoot
  exponent := Elkies28.K28R069.datum163.exponent
  root0 := Elkies28.K28R069.datum163.root
  root1 := Elkies28.K28R069.datum164.root
  root2 := Elkies28.K28R069.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13980, by decide⟩ ⟨13981, by decide⟩ ⟨13982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135965) = [(13980, 2), (13981, 2), (13982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum163 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum164 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum165 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum163 (mem069 Elkies28.K28R069.datum163 hm0) ⟨13980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum164 (mem069 Elkies28.K28R069.datum164 hm1) ⟨13981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum165 (mem069 Elkies28.K28R069.datum165 hm2) ⟨13982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135965

namespace Row135966
local instance : Fact (Nat.Prime 151009) := ⟨Elkies28.K28R069.datum168.prime⟩
noncomputable def split : SplitData 151009 where
  t0 := Elkies28.K28R069.datum168.translatedRoot
  t1 := Elkies28.K28R069.datum169.translatedRoot
  t2 := Elkies28.K28R069.datum170.translatedRoot
  exponent := Elkies28.K28R069.datum168.exponent
  root0 := Elkies28.K28R069.datum168.root
  root1 := Elkies28.K28R069.datum169.root
  root2 := Elkies28.K28R069.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13985, by decide⟩ ⟨13986, by decide⟩ ⟨13987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135966) = [(13985, 2), (13986, 2), (13987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum168 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum169 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum170 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum168 (mem069 Elkies28.K28R069.datum168 hm0) ⟨13985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum169 (mem069 Elkies28.K28R069.datum169 hm1) ⟨13986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum170 (mem069 Elkies28.K28R069.datum170 hm2) ⟨13987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135966

namespace Row135967
local instance : Fact (Nat.Prime 151121) := ⟨Elkies28.K28R069.datum175.prime⟩
noncomputable def split : SplitData 151121 where
  t0 := Elkies28.K28R069.datum175.translatedRoot
  t1 := Elkies28.K28R069.datum176.translatedRoot
  t2 := Elkies28.K28R069.datum177.translatedRoot
  exponent := Elkies28.K28R069.datum175.exponent
  root0 := Elkies28.K28R069.datum175.root
  root1 := Elkies28.K28R069.datum176.root
  root2 := Elkies28.K28R069.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13992, by decide⟩ ⟨13993, by decide⟩ ⟨13994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135967) = [(13992, 2), (13993, 2), (13994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum175 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum176 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum177 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum175 (mem069 Elkies28.K28R069.datum175 hm0) ⟨13992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum176 (mem069 Elkies28.K28R069.datum176 hm1) ⟨13993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum177 (mem069 Elkies28.K28R069.datum177 hm2) ⟨13994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135967

namespace Row135968
local instance : Fact (Nat.Prime 151189) := ⟨Elkies28.K28R069.datum181.prime⟩
noncomputable def split : SplitData 151189 where
  t0 := Elkies28.K28R069.datum181.translatedRoot
  t1 := Elkies28.K28R069.datum182.translatedRoot
  t2 := Elkies28.K28R069.datum183.translatedRoot
  exponent := Elkies28.K28R069.datum181.exponent
  root0 := Elkies28.K28R069.datum181.root
  root1 := Elkies28.K28R069.datum182.root
  root2 := Elkies28.K28R069.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨13998, by decide⟩ ⟨13999, by decide⟩ ⟨14000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135968) = [(13998, 2), (13999, 2), (14000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum181 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum182 ∈ Elkies28.K28C069.rawData := by simp [Elkies28.K28C069.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum183 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum181 (mem069 Elkies28.K28R069.datum181 hm0) ⟨13998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum182 (mem069 Elkies28.K28R069.datum182 hm1) ⟨13999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum183 (mem070 Elkies28.K28R069.datum183 hm2) ⟨14000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135968

namespace Row135969
local instance : Fact (Nat.Prime 151237) := ⟨Elkies28.K28R069.datum186.prime⟩
noncomputable def split : SplitData 151237 where
  t0 := Elkies28.K28R069.datum186.translatedRoot
  t1 := Elkies28.K28R069.datum187.translatedRoot
  t2 := Elkies28.K28R069.datum188.translatedRoot
  exponent := Elkies28.K28R069.datum186.exponent
  root0 := Elkies28.K28R069.datum186.root
  root1 := Elkies28.K28R069.datum187.root
  root2 := Elkies28.K28R069.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14003, by decide⟩ ⟨14004, by decide⟩ ⟨14005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135969) = [(14003, 2), (14004, 2), (14005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum186 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum187 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum188 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum186 (mem070 Elkies28.K28R069.datum186 hm0) ⟨14003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum187 (mem070 Elkies28.K28R069.datum187 hm1) ⟨14004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum188 (mem070 Elkies28.K28R069.datum188 hm2) ⟨14005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135969

namespace Row135970
local instance : Fact (Nat.Prime 151337) := ⟨Elkies28.K28R069.datum196.prime⟩
noncomputable def split : SplitData 151337 where
  t0 := Elkies28.K28R069.datum196.translatedRoot
  t1 := Elkies28.K28R069.datum197.translatedRoot
  t2 := Elkies28.K28R069.datum198.translatedRoot
  exponent := Elkies28.K28R069.datum196.exponent
  root0 := Elkies28.K28R069.datum196.root
  root1 := Elkies28.K28R069.datum197.root
  root2 := Elkies28.K28R069.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14013, by decide⟩ ⟨14014, by decide⟩ ⟨14015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135970) = [(14013, 2), (14014, 2), (14015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum196 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum197 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R069.datum198 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R069.datum196 (mem070 Elkies28.K28R069.datum196 hm0) ⟨14013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum197 (mem070 Elkies28.K28R069.datum197 hm1) ⟨14014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R069.datum198 (mem070 Elkies28.K28R069.datum198 hm2) ⟨14015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135970

namespace Row135971
local instance : Fact (Nat.Prime 151357) := ⟨Elkies28.K28R070.datum000.prime⟩
noncomputable def split : SplitData 151357 where
  t0 := Elkies28.K28R070.datum000.translatedRoot
  t1 := Elkies28.K28R070.datum001.translatedRoot
  t2 := Elkies28.K28R070.datum002.translatedRoot
  exponent := Elkies28.K28R070.datum000.exponent
  root0 := Elkies28.K28R070.datum000.root
  root1 := Elkies28.K28R070.datum001.root
  root2 := Elkies28.K28R070.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14017, by decide⟩ ⟨14018, by decide⟩ ⟨14019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135971) = [(14017, 2), (14018, 2), (14019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum000 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum001 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum002 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum000 (mem070 Elkies28.K28R070.datum000 hm0) ⟨14017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum001 (mem070 Elkies28.K28R070.datum001 hm1) ⟨14018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum002 (mem070 Elkies28.K28R070.datum002 hm2) ⟨14019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135971

namespace Row135972
local instance : Fact (Nat.Prime 151381) := ⟨Elkies28.K28R070.datum004.prime⟩
noncomputable def split : SplitData 151381 where
  t0 := Elkies28.K28R070.datum004.translatedRoot
  t1 := Elkies28.K28R070.datum005.translatedRoot
  t2 := Elkies28.K28R070.datum006.translatedRoot
  exponent := Elkies28.K28R070.datum004.exponent
  root0 := Elkies28.K28R070.datum004.root
  root1 := Elkies28.K28R070.datum005.root
  root2 := Elkies28.K28R070.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14021, by decide⟩ ⟨14022, by decide⟩ ⟨14023, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135972) = [(14021, 2), (14022, 2), (14023, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum004 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum005 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum006 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum004 (mem070 Elkies28.K28R070.datum004 hm0) ⟨14021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum005 (mem070 Elkies28.K28R070.datum005 hm1) ⟨14022, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum006 (mem070 Elkies28.K28R070.datum006 hm2) ⟨14023, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135972

namespace Row135973
local instance : Fact (Nat.Prime 151391) := ⟨Elkies28.K28R070.datum007.prime⟩
noncomputable def split : SplitData 151391 where
  t0 := Elkies28.K28R070.datum007.translatedRoot
  t1 := Elkies28.K28R070.datum008.translatedRoot
  t2 := Elkies28.K28R070.datum009.translatedRoot
  exponent := Elkies28.K28R070.datum007.exponent
  root0 := Elkies28.K28R070.datum007.root
  root1 := Elkies28.K28R070.datum008.root
  root2 := Elkies28.K28R070.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14024, by decide⟩ ⟨14025, by decide⟩ ⟨14026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135973) = [(14024, 2), (14025, 2), (14026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum007 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum008 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum009 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum007 (mem070 Elkies28.K28R070.datum007 hm0) ⟨14024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum008 (mem070 Elkies28.K28R070.datum008 hm1) ⟨14025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum009 (mem070 Elkies28.K28R070.datum009 hm2) ⟨14026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135973

namespace Row135974
local instance : Fact (Nat.Prime 151523) := ⟨Elkies28.K28R070.datum016.prime⟩
noncomputable def split : SplitData 151523 where
  t0 := Elkies28.K28R070.datum016.translatedRoot
  t1 := Elkies28.K28R070.datum017.translatedRoot
  t2 := Elkies28.K28R070.datum018.translatedRoot
  exponent := Elkies28.K28R070.datum016.exponent
  root0 := Elkies28.K28R070.datum016.root
  root1 := Elkies28.K28R070.datum017.root
  root2 := Elkies28.K28R070.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14033, by decide⟩ ⟨14034, by decide⟩ ⟨14035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135974) = [(14033, 2), (14034, 2), (14035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum016 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum017 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum018 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum016 (mem070 Elkies28.K28R070.datum016 hm0) ⟨14033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum017 (mem070 Elkies28.K28R070.datum017 hm1) ⟨14034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum018 (mem070 Elkies28.K28R070.datum018 hm2) ⟨14035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135974

namespace Row135975
local instance : Fact (Nat.Prime 151531) := ⟨Elkies28.K28R070.datum019.prime⟩
noncomputable def split : SplitData 151531 where
  t0 := Elkies28.K28R070.datum019.translatedRoot
  t1 := Elkies28.K28R070.datum020.translatedRoot
  t2 := Elkies28.K28R070.datum021.translatedRoot
  exponent := Elkies28.K28R070.datum019.exponent
  root0 := Elkies28.K28R070.datum019.root
  root1 := Elkies28.K28R070.datum020.root
  root2 := Elkies28.K28R070.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14036, by decide⟩ ⟨14037, by decide⟩ ⟨14038, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135975) = [(14036, 2), (14037, 2), (14038, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum019 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum020 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum021 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum019 (mem070 Elkies28.K28R070.datum019 hm0) ⟨14036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum020 (mem070 Elkies28.K28R070.datum020 hm1) ⟨14037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum021 (mem070 Elkies28.K28R070.datum021 hm2) ⟨14038, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135975

namespace Row135976
local instance : Fact (Nat.Prime 151561) := ⟨Elkies28.K28R070.datum024.prime⟩
noncomputable def split : SplitData 151561 where
  t0 := Elkies28.K28R070.datum024.translatedRoot
  t1 := Elkies28.K28R070.datum025.translatedRoot
  t2 := Elkies28.K28R070.datum026.translatedRoot
  exponent := Elkies28.K28R070.datum024.exponent
  root0 := Elkies28.K28R070.datum024.root
  root1 := Elkies28.K28R070.datum025.root
  root2 := Elkies28.K28R070.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14041, by decide⟩ ⟨14042, by decide⟩ ⟨14043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135976) = [(14041, 2), (14042, 2), (14043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum024 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum025 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum026 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum024 (mem070 Elkies28.K28R070.datum024 hm0) ⟨14041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum025 (mem070 Elkies28.K28R070.datum025 hm1) ⟨14042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum026 (mem070 Elkies28.K28R070.datum026 hm2) ⟨14043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135976

namespace Row135977
local instance : Fact (Nat.Prime 151573) := ⟨Elkies28.K28R070.datum027.prime⟩
noncomputable def split : SplitData 151573 where
  t0 := Elkies28.K28R070.datum027.translatedRoot
  t1 := Elkies28.K28R070.datum028.translatedRoot
  t2 := Elkies28.K28R070.datum029.translatedRoot
  exponent := Elkies28.K28R070.datum027.exponent
  root0 := Elkies28.K28R070.datum027.root
  root1 := Elkies28.K28R070.datum028.root
  root2 := Elkies28.K28R070.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14044, by decide⟩ ⟨14045, by decide⟩ ⟨14046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135977) = [(14044, 2), (14045, 2), (14046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum027 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum028 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum029 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum027 (mem070 Elkies28.K28R070.datum027 hm0) ⟨14044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum028 (mem070 Elkies28.K28R070.datum028 hm1) ⟨14045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum029 (mem070 Elkies28.K28R070.datum029 hm2) ⟨14046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135977

namespace Row135978
local instance : Fact (Nat.Prime 151643) := ⟨Elkies28.K28R070.datum033.prime⟩
noncomputable def split : SplitData 151643 where
  t0 := Elkies28.K28R070.datum033.translatedRoot
  t1 := Elkies28.K28R070.datum034.translatedRoot
  t2 := Elkies28.K28R070.datum035.translatedRoot
  exponent := Elkies28.K28R070.datum033.exponent
  root0 := Elkies28.K28R070.datum033.root
  root1 := Elkies28.K28R070.datum034.root
  root2 := Elkies28.K28R070.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14050, by decide⟩ ⟨14051, by decide⟩ ⟨14052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135978) = [(14050, 2), (14051, 2), (14052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum033 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum034 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum035 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum033 (mem070 Elkies28.K28R070.datum033 hm0) ⟨14050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum034 (mem070 Elkies28.K28R070.datum034 hm1) ⟨14051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum035 (mem070 Elkies28.K28R070.datum035 hm2) ⟨14052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135978

namespace Row135979
local instance : Fact (Nat.Prime 151693) := ⟨Elkies28.K28R070.datum040.prime⟩
noncomputable def split : SplitData 151693 where
  t0 := Elkies28.K28R070.datum040.translatedRoot
  t1 := Elkies28.K28R070.datum041.translatedRoot
  t2 := Elkies28.K28R070.datum042.translatedRoot
  exponent := Elkies28.K28R070.datum040.exponent
  root0 := Elkies28.K28R070.datum040.root
  root1 := Elkies28.K28R070.datum041.root
  root2 := Elkies28.K28R070.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14057, by decide⟩ ⟨14058, by decide⟩ ⟨14059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135979) = [(14057, 2), (14058, 2), (14059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum040 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum041 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum042 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum040 (mem070 Elkies28.K28R070.datum040 hm0) ⟨14057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum041 (mem070 Elkies28.K28R070.datum041 hm1) ⟨14058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum042 (mem070 Elkies28.K28R070.datum042 hm2) ⟨14059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135979

namespace Row135980
local instance : Fact (Nat.Prime 151717) := ⟨Elkies28.K28R070.datum044.prime⟩
noncomputable def split : SplitData 151717 where
  t0 := Elkies28.K28R070.datum044.translatedRoot
  t1 := Elkies28.K28R070.datum045.translatedRoot
  t2 := Elkies28.K28R070.datum046.translatedRoot
  exponent := Elkies28.K28R070.datum044.exponent
  root0 := Elkies28.K28R070.datum044.root
  root1 := Elkies28.K28R070.datum045.root
  root2 := Elkies28.K28R070.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14061, by decide⟩ ⟨14062, by decide⟩ ⟨14063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135980) = [(14061, 2), (14062, 2), (14063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum044 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum045 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum046 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum044 (mem070 Elkies28.K28R070.datum044 hm0) ⟨14061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum045 (mem070 Elkies28.K28R070.datum045 hm1) ⟨14062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum046 (mem070 Elkies28.K28R070.datum046 hm2) ⟨14063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135980

namespace Row135981
local instance : Fact (Nat.Prime 151733) := ⟨Elkies28.K28R070.datum048.prime⟩
noncomputable def split : SplitData 151733 where
  t0 := Elkies28.K28R070.datum048.translatedRoot
  t1 := Elkies28.K28R070.datum049.translatedRoot
  t2 := Elkies28.K28R070.datum050.translatedRoot
  exponent := Elkies28.K28R070.datum048.exponent
  root0 := Elkies28.K28R070.datum048.root
  root1 := Elkies28.K28R070.datum049.root
  root2 := Elkies28.K28R070.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14065, by decide⟩ ⟨14066, by decide⟩ ⟨14067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135981) = [(14065, 2), (14066, 2), (14067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum048 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum049 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum050 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum048 (mem070 Elkies28.K28R070.datum048 hm0) ⟨14065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum049 (mem070 Elkies28.K28R070.datum049 hm1) ⟨14066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum050 (mem070 Elkies28.K28R070.datum050 hm2) ⟨14067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135981

namespace Row135982
local instance : Fact (Nat.Prime 151813) := ⟨Elkies28.K28R070.datum053.prime⟩
noncomputable def split : SplitData 151813 where
  t0 := Elkies28.K28R070.datum053.translatedRoot
  t1 := Elkies28.K28R070.datum054.translatedRoot
  t2 := Elkies28.K28R070.datum055.translatedRoot
  exponent := Elkies28.K28R070.datum053.exponent
  root0 := Elkies28.K28R070.datum053.root
  root1 := Elkies28.K28R070.datum054.root
  root2 := Elkies28.K28R070.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14070, by decide⟩ ⟨14071, by decide⟩ ⟨14072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135982) = [(14070, 2), (14071, 2), (14072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum053 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum054 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum055 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum053 (mem070 Elkies28.K28R070.datum053 hm0) ⟨14070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum054 (mem070 Elkies28.K28R070.datum054 hm1) ⟨14071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum055 (mem070 Elkies28.K28R070.datum055 hm2) ⟨14072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135982

namespace Row135983
local instance : Fact (Nat.Prime 152027) := ⟨Elkies28.K28R070.datum065.prime⟩
noncomputable def split : SplitData 152027 where
  t0 := Elkies28.K28R070.datum065.translatedRoot
  t1 := Elkies28.K28R070.datum066.translatedRoot
  t2 := Elkies28.K28R070.datum067.translatedRoot
  exponent := Elkies28.K28R070.datum065.exponent
  root0 := Elkies28.K28R070.datum065.root
  root1 := Elkies28.K28R070.datum066.root
  root2 := Elkies28.K28R070.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14082, by decide⟩ ⟨14083, by decide⟩ ⟨14084, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135983) = [(14082, 2), (14083, 2), (14084, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum065 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum066 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum067 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum065 (mem070 Elkies28.K28R070.datum065 hm0) ⟨14082, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum066 (mem070 Elkies28.K28R070.datum066 hm1) ⟨14083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum067 (mem070 Elkies28.K28R070.datum067 hm2) ⟨14084, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135983

namespace Row135984
local instance : Fact (Nat.Prime 152039) := ⟨Elkies28.K28R070.datum068.prime⟩
noncomputable def split : SplitData 152039 where
  t0 := Elkies28.K28R070.datum068.translatedRoot
  t1 := Elkies28.K28R070.datum069.translatedRoot
  t2 := Elkies28.K28R070.datum070.translatedRoot
  exponent := Elkies28.K28R070.datum068.exponent
  root0 := Elkies28.K28R070.datum068.root
  root1 := Elkies28.K28R070.datum069.root
  root2 := Elkies28.K28R070.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14085, by decide⟩ ⟨14086, by decide⟩ ⟨14087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135984) = [(14085, 2), (14086, 2), (14087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum068 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum069 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum070 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum068 (mem070 Elkies28.K28R070.datum068 hm0) ⟨14085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum069 (mem070 Elkies28.K28R070.datum069 hm1) ⟨14086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum070 (mem070 Elkies28.K28R070.datum070 hm2) ⟨14087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135984

namespace Row135985
local instance : Fact (Nat.Prime 152077) := ⟨Elkies28.K28R070.datum072.prime⟩
noncomputable def split : SplitData 152077 where
  t0 := Elkies28.K28R070.datum072.translatedRoot
  t1 := Elkies28.K28R070.datum073.translatedRoot
  t2 := Elkies28.K28R070.datum074.translatedRoot
  exponent := Elkies28.K28R070.datum072.exponent
  root0 := Elkies28.K28R070.datum072.root
  root1 := Elkies28.K28R070.datum073.root
  root2 := Elkies28.K28R070.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14089, by decide⟩ ⟨14090, by decide⟩ ⟨14091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135985) = [(14089, 2), (14090, 2), (14091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum072 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum073 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum074 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum072 (mem070 Elkies28.K28R070.datum072 hm0) ⟨14089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum073 (mem070 Elkies28.K28R070.datum073 hm1) ⟨14090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum074 (mem070 Elkies28.K28R070.datum074 hm2) ⟨14091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135985

namespace Row135986
local instance : Fact (Nat.Prime 152219) := ⟨Elkies28.K28R070.datum084.prime⟩
noncomputable def split : SplitData 152219 where
  t0 := Elkies28.K28R070.datum084.translatedRoot
  t1 := Elkies28.K28R070.datum085.translatedRoot
  t2 := Elkies28.K28R070.datum086.translatedRoot
  exponent := Elkies28.K28R070.datum084.exponent
  root0 := Elkies28.K28R070.datum084.root
  root1 := Elkies28.K28R070.datum085.root
  root2 := Elkies28.K28R070.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14101, by decide⟩ ⟨14102, by decide⟩ ⟨14103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135986) = [(14101, 2), (14102, 2), (14103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum084 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum085 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum086 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum084 (mem070 Elkies28.K28R070.datum084 hm0) ⟨14101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum085 (mem070 Elkies28.K28R070.datum085 hm1) ⟨14102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum086 (mem070 Elkies28.K28R070.datum086 hm2) ⟨14103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135986

namespace Row135987
local instance : Fact (Nat.Prime 152231) := ⟨Elkies28.K28R070.datum087.prime⟩
noncomputable def split : SplitData 152231 where
  t0 := Elkies28.K28R070.datum087.translatedRoot
  t1 := Elkies28.K28R070.datum088.translatedRoot
  t2 := Elkies28.K28R070.datum089.translatedRoot
  exponent := Elkies28.K28R070.datum087.exponent
  root0 := Elkies28.K28R070.datum087.root
  root1 := Elkies28.K28R070.datum088.root
  root2 := Elkies28.K28R070.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14104, by decide⟩ ⟨14105, by decide⟩ ⟨14106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135987) = [(14104, 2), (14105, 2), (14106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum087 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum088 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum089 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum087 (mem070 Elkies28.K28R070.datum087 hm0) ⟨14104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum088 (mem070 Elkies28.K28R070.datum088 hm1) ⟨14105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum089 (mem070 Elkies28.K28R070.datum089 hm2) ⟨14106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135987

namespace Row135988
local instance : Fact (Nat.Prime 152239) := ⟨Elkies28.K28R070.datum090.prime⟩
noncomputable def split : SplitData 152239 where
  t0 := Elkies28.K28R070.datum090.translatedRoot
  t1 := Elkies28.K28R070.datum091.translatedRoot
  t2 := Elkies28.K28R070.datum092.translatedRoot
  exponent := Elkies28.K28R070.datum090.exponent
  root0 := Elkies28.K28R070.datum090.root
  root1 := Elkies28.K28R070.datum091.root
  root2 := Elkies28.K28R070.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14107, by decide⟩ ⟨14108, by decide⟩ ⟨14109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135988) = [(14107, 2), (14108, 2), (14109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum090 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum091 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum092 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum090 (mem070 Elkies28.K28R070.datum090 hm0) ⟨14107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum091 (mem070 Elkies28.K28R070.datum091 hm1) ⟨14108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum092 (mem070 Elkies28.K28R070.datum092 hm2) ⟨14109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135988

namespace Row135989
local instance : Fact (Nat.Prime 152249) := ⟨Elkies28.K28R070.datum093.prime⟩
noncomputable def split : SplitData 152249 where
  t0 := Elkies28.K28R070.datum093.translatedRoot
  t1 := Elkies28.K28R070.datum094.translatedRoot
  t2 := Elkies28.K28R070.datum095.translatedRoot
  exponent := Elkies28.K28R070.datum093.exponent
  root0 := Elkies28.K28R070.datum093.root
  root1 := Elkies28.K28R070.datum094.root
  root2 := Elkies28.K28R070.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14110, by decide⟩ ⟨14111, by decide⟩ ⟨14112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135989) = [(14110, 2), (14111, 2), (14112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum093 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum094 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum095 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum093 (mem070 Elkies28.K28R070.datum093 hm0) ⟨14110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum094 (mem070 Elkies28.K28R070.datum094 hm1) ⟨14111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum095 (mem070 Elkies28.K28R070.datum095 hm2) ⟨14112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135989

namespace Row135990
local instance : Fact (Nat.Prime 152377) := ⟨Elkies28.K28R070.datum099.prime⟩
noncomputable def split : SplitData 152377 where
  t0 := Elkies28.K28R070.datum099.translatedRoot
  t1 := Elkies28.K28R070.datum100.translatedRoot
  t2 := Elkies28.K28R070.datum101.translatedRoot
  exponent := Elkies28.K28R070.datum099.exponent
  root0 := Elkies28.K28R070.datum099.root
  root1 := Elkies28.K28R070.datum100.root
  root2 := Elkies28.K28R070.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14116, by decide⟩ ⟨14117, by decide⟩ ⟨14118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135990) = [(14116, 2), (14117, 2), (14118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum099 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum100 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum101 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum099 (mem070 Elkies28.K28R070.datum099 hm0) ⟨14116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum100 (mem070 Elkies28.K28R070.datum100 hm1) ⟨14117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum101 (mem070 Elkies28.K28R070.datum101 hm2) ⟨14118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135990

namespace Row135991
local instance : Fact (Nat.Prime 152389) := ⟨Elkies28.K28R070.datum103.prime⟩
noncomputable def split : SplitData 152389 where
  t0 := Elkies28.K28R070.datum103.translatedRoot
  t1 := Elkies28.K28R070.datum104.translatedRoot
  t2 := Elkies28.K28R070.datum105.translatedRoot
  exponent := Elkies28.K28R070.datum103.exponent
  root0 := Elkies28.K28R070.datum103.root
  root1 := Elkies28.K28R070.datum104.root
  root2 := Elkies28.K28R070.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14120, by decide⟩ ⟨14121, by decide⟩ ⟨14122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135991) = [(14120, 2), (14121, 2), (14122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum103 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum104 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum105 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum103 (mem070 Elkies28.K28R070.datum103 hm0) ⟨14120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum104 (mem070 Elkies28.K28R070.datum104 hm1) ⟨14121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum105 (mem070 Elkies28.K28R070.datum105 hm2) ⟨14122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135991

namespace Row135992
local instance : Fact (Nat.Prime 152419) := ⟨Elkies28.K28R070.datum108.prime⟩
noncomputable def split : SplitData 152419 where
  t0 := Elkies28.K28R070.datum108.translatedRoot
  t1 := Elkies28.K28R070.datum109.translatedRoot
  t2 := Elkies28.K28R070.datum110.translatedRoot
  exponent := Elkies28.K28R070.datum108.exponent
  root0 := Elkies28.K28R070.datum108.root
  root1 := Elkies28.K28R070.datum109.root
  root2 := Elkies28.K28R070.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14125, by decide⟩ ⟨14126, by decide⟩ ⟨14127, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135992) = [(14125, 2), (14126, 2), (14127, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum108 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum109 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum110 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum108 (mem070 Elkies28.K28R070.datum108 hm0) ⟨14125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum109 (mem070 Elkies28.K28R070.datum109 hm1) ⟨14126, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum110 (mem070 Elkies28.K28R070.datum110 hm2) ⟨14127, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135992

namespace Row135993
local instance : Fact (Nat.Prime 152429) := ⟨Elkies28.K28R070.datum111.prime⟩
noncomputable def split : SplitData 152429 where
  t0 := Elkies28.K28R070.datum111.translatedRoot
  t1 := Elkies28.K28R070.datum112.translatedRoot
  t2 := Elkies28.K28R070.datum113.translatedRoot
  exponent := Elkies28.K28R070.datum111.exponent
  root0 := Elkies28.K28R070.datum111.root
  root1 := Elkies28.K28R070.datum112.root
  root2 := Elkies28.K28R070.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14128, by decide⟩ ⟨14129, by decide⟩ ⟨14130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135993) = [(14128, 2), (14129, 2), (14130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum111 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum112 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum113 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum111 (mem070 Elkies28.K28R070.datum111 hm0) ⟨14128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum112 (mem070 Elkies28.K28R070.datum112 hm1) ⟨14129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum113 (mem070 Elkies28.K28R070.datum113 hm2) ⟨14130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135993

namespace Row135994
local instance : Fact (Nat.Prime 152533) := ⟨Elkies28.K28R070.datum119.prime⟩
noncomputable def split : SplitData 152533 where
  t0 := Elkies28.K28R070.datum119.translatedRoot
  t1 := Elkies28.K28R070.datum120.translatedRoot
  t2 := Elkies28.K28R070.datum121.translatedRoot
  exponent := Elkies28.K28R070.datum119.exponent
  root0 := Elkies28.K28R070.datum119.root
  root1 := Elkies28.K28R070.datum120.root
  root2 := Elkies28.K28R070.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14136, by decide⟩ ⟨14137, by decide⟩ ⟨14138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135994) = [(14136, 2), (14137, 2), (14138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum119 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum120 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum121 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum119 (mem070 Elkies28.K28R070.datum119 hm0) ⟨14136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum120 (mem070 Elkies28.K28R070.datum120 hm1) ⟨14137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum121 (mem070 Elkies28.K28R070.datum121 hm2) ⟨14138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135994

namespace Row135995
local instance : Fact (Nat.Prime 152723) := ⟨Elkies28.K28R070.datum129.prime⟩
noncomputable def split : SplitData 152723 where
  t0 := Elkies28.K28R070.datum129.translatedRoot
  t1 := Elkies28.K28R070.datum130.translatedRoot
  t2 := Elkies28.K28R070.datum131.translatedRoot
  exponent := Elkies28.K28R070.datum129.exponent
  root0 := Elkies28.K28R070.datum129.root
  root1 := Elkies28.K28R070.datum130.root
  root2 := Elkies28.K28R070.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14146, by decide⟩ ⟨14147, by decide⟩ ⟨14148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135995) = [(14146, 2), (14147, 2), (14148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum129 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum130 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum131 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum129 (mem070 Elkies28.K28R070.datum129 hm0) ⟨14146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum130 (mem070 Elkies28.K28R070.datum130 hm1) ⟨14147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum131 (mem070 Elkies28.K28R070.datum131 hm2) ⟨14148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135995

namespace Row135996
local instance : Fact (Nat.Prime 152729) := ⟨Elkies28.K28R070.datum132.prime⟩
noncomputable def split : SplitData 152729 where
  t0 := Elkies28.K28R070.datum132.translatedRoot
  t1 := Elkies28.K28R070.datum133.translatedRoot
  t2 := Elkies28.K28R070.datum134.translatedRoot
  exponent := Elkies28.K28R070.datum132.exponent
  root0 := Elkies28.K28R070.datum132.root
  root1 := Elkies28.K28R070.datum133.root
  root2 := Elkies28.K28R070.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14149, by decide⟩ ⟨14150, by decide⟩ ⟨14151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135996) = [(14149, 2), (14150, 2), (14151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum132 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum133 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum134 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum132 (mem070 Elkies28.K28R070.datum132 hm0) ⟨14149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum133 (mem070 Elkies28.K28R070.datum133 hm1) ⟨14150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum134 (mem070 Elkies28.K28R070.datum134 hm2) ⟨14151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135996

namespace Row135997
local instance : Fact (Nat.Prime 152777) := ⟨Elkies28.K28R070.datum136.prime⟩
noncomputable def split : SplitData 152777 where
  t0 := Elkies28.K28R070.datum136.translatedRoot
  t1 := Elkies28.K28R070.datum137.translatedRoot
  t2 := Elkies28.K28R070.datum138.translatedRoot
  exponent := Elkies28.K28R070.datum136.exponent
  root0 := Elkies28.K28R070.datum136.root
  root1 := Elkies28.K28R070.datum137.root
  root2 := Elkies28.K28R070.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14153, by decide⟩ ⟨14154, by decide⟩ ⟨14155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135997) = [(14153, 2), (14154, 2), (14155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum136 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum137 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum138 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum136 (mem070 Elkies28.K28R070.datum136 hm0) ⟨14153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum137 (mem070 Elkies28.K28R070.datum137 hm1) ⟨14154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum138 (mem070 Elkies28.K28R070.datum138 hm2) ⟨14155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135997

namespace Row135998
local instance : Fact (Nat.Prime 152809) := ⟨Elkies28.K28R070.datum139.prime⟩
noncomputable def split : SplitData 152809 where
  t0 := Elkies28.K28R070.datum139.translatedRoot
  t1 := Elkies28.K28R070.datum140.translatedRoot
  t2 := Elkies28.K28R070.datum141.translatedRoot
  exponent := Elkies28.K28R070.datum139.exponent
  root0 := Elkies28.K28R070.datum139.root
  root1 := Elkies28.K28R070.datum140.root
  root2 := Elkies28.K28R070.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14156, by decide⟩ ⟨14157, by decide⟩ ⟨14158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135998) = [(14156, 2), (14157, 2), (14158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum139 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum140 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum141 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum139 (mem070 Elkies28.K28R070.datum139 hm0) ⟨14156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum140 (mem070 Elkies28.K28R070.datum140 hm1) ⟨14157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum141 (mem070 Elkies28.K28R070.datum141 hm2) ⟨14158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135998

namespace Row135999
local instance : Fact (Nat.Prime 152839) := ⟨Elkies28.K28R070.datum146.prime⟩
noncomputable def split : SplitData 152839 where
  t0 := Elkies28.K28R070.datum146.translatedRoot
  t1 := Elkies28.K28R070.datum147.translatedRoot
  t2 := Elkies28.K28R070.datum148.translatedRoot
  exponent := Elkies28.K28R070.datum146.exponent
  root0 := Elkies28.K28R070.datum146.root
  root1 := Elkies28.K28R070.datum147.root
  root2 := Elkies28.K28R070.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14163, by decide⟩ ⟨14164, by decide⟩ ⟨14165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135999) = [(14163, 2), (14164, 2), (14165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum146 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum147 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum148 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum146 (mem070 Elkies28.K28R070.datum146 hm0) ⟨14163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum147 (mem070 Elkies28.K28R070.datum147 hm1) ⟨14164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum148 (mem070 Elkies28.K28R070.datum148 hm2) ⟨14165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135999

namespace Row136000
local instance : Fact (Nat.Prime 152989) := ⟨Elkies28.K28R070.datum157.prime⟩
noncomputable def split : SplitData 152989 where
  t0 := Elkies28.K28R070.datum157.translatedRoot
  t1 := Elkies28.K28R070.datum158.translatedRoot
  t2 := Elkies28.K28R070.datum159.translatedRoot
  exponent := Elkies28.K28R070.datum157.exponent
  root0 := Elkies28.K28R070.datum157.root
  root1 := Elkies28.K28R070.datum158.root
  root2 := Elkies28.K28R070.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14174, by decide⟩ ⟨14175, by decide⟩ ⟨14176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136000) = [(14174, 2), (14175, 2), (14176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum157 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum158 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum159 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum157 (mem070 Elkies28.K28R070.datum157 hm0) ⟨14174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum158 (mem070 Elkies28.K28R070.datum158 hm1) ⟨14175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum159 (mem070 Elkies28.K28R070.datum159 hm2) ⟨14176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136000

namespace Row136001
local instance : Fact (Nat.Prime 153001) := ⟨Elkies28.K28R070.datum161.prime⟩
noncomputable def split : SplitData 153001 where
  t0 := Elkies28.K28R070.datum161.translatedRoot
  t1 := Elkies28.K28R070.datum162.translatedRoot
  t2 := Elkies28.K28R070.datum163.translatedRoot
  exponent := Elkies28.K28R070.datum161.exponent
  root0 := Elkies28.K28R070.datum161.root
  root1 := Elkies28.K28R070.datum162.root
  root2 := Elkies28.K28R070.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14178, by decide⟩ ⟨14179, by decide⟩ ⟨14180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136001) = [(14178, 2), (14179, 2), (14180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum161 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum162 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum163 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum161 (mem070 Elkies28.K28R070.datum161 hm0) ⟨14178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum162 (mem070 Elkies28.K28R070.datum162 hm1) ⟨14179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum163 (mem070 Elkies28.K28R070.datum163 hm2) ⟨14180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136001

namespace Row136002
local instance : Fact (Nat.Prime 153073) := ⟨Elkies28.K28R070.datum167.prime⟩
noncomputable def split : SplitData 153073 where
  t0 := Elkies28.K28R070.datum167.translatedRoot
  t1 := Elkies28.K28R070.datum168.translatedRoot
  t2 := Elkies28.K28R070.datum169.translatedRoot
  exponent := Elkies28.K28R070.datum167.exponent
  root0 := Elkies28.K28R070.datum167.root
  root1 := Elkies28.K28R070.datum168.root
  root2 := Elkies28.K28R070.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14184, by decide⟩ ⟨14185, by decide⟩ ⟨14186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136002) = [(14184, 2), (14185, 2), (14186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum167 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum168 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum169 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum167 (mem070 Elkies28.K28R070.datum167 hm0) ⟨14184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum168 (mem070 Elkies28.K28R070.datum168 hm1) ⟨14185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum169 (mem070 Elkies28.K28R070.datum169 hm2) ⟨14186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136002

namespace Row136003
local instance : Fact (Nat.Prime 153133) := ⟨Elkies28.K28R070.datum173.prime⟩
noncomputable def split : SplitData 153133 where
  t0 := Elkies28.K28R070.datum173.translatedRoot
  t1 := Elkies28.K28R070.datum174.translatedRoot
  t2 := Elkies28.K28R070.datum175.translatedRoot
  exponent := Elkies28.K28R070.datum173.exponent
  root0 := Elkies28.K28R070.datum173.root
  root1 := Elkies28.K28R070.datum174.root
  root2 := Elkies28.K28R070.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14190, by decide⟩ ⟨14191, by decide⟩ ⟨14192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136003) = [(14190, 2), (14191, 2), (14192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum173 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum174 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum175 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum173 (mem070 Elkies28.K28R070.datum173 hm0) ⟨14190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum174 (mem070 Elkies28.K28R070.datum174 hm1) ⟨14191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum175 (mem070 Elkies28.K28R070.datum175 hm2) ⟨14192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136003

namespace Row136004
local instance : Fact (Nat.Prime 153271) := ⟨Elkies28.K28R070.datum179.prime⟩
noncomputable def split : SplitData 153271 where
  t0 := Elkies28.K28R070.datum179.translatedRoot
  t1 := Elkies28.K28R070.datum180.translatedRoot
  t2 := Elkies28.K28R070.datum181.translatedRoot
  exponent := Elkies28.K28R070.datum179.exponent
  root0 := Elkies28.K28R070.datum179.root
  root1 := Elkies28.K28R070.datum180.root
  root2 := Elkies28.K28R070.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14196, by decide⟩ ⟨14197, by decide⟩ ⟨14198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136004) = [(14196, 2), (14197, 2), (14198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum179 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum180 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum181 ∈ Elkies28.K28C070.rawData := by simp [Elkies28.K28C070.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum179 (mem070 Elkies28.K28R070.datum179 hm0) ⟨14196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum180 (mem070 Elkies28.K28R070.datum180 hm1) ⟨14197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum181 (mem070 Elkies28.K28R070.datum181 hm2) ⟨14198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136004

namespace Row136005
local instance : Fact (Nat.Prime 153353) := ⟨Elkies28.K28R070.datum184.prime⟩
noncomputable def split : SplitData 153353 where
  t0 := Elkies28.K28R070.datum184.translatedRoot
  t1 := Elkies28.K28R070.datum185.translatedRoot
  t2 := Elkies28.K28R070.datum186.translatedRoot
  exponent := Elkies28.K28R070.datum184.exponent
  root0 := Elkies28.K28R070.datum184.root
  root1 := Elkies28.K28R070.datum185.root
  root2 := Elkies28.K28R070.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14201, by decide⟩ ⟨14202, by decide⟩ ⟨14203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136005) = [(14201, 2), (14202, 2), (14203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum184 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum185 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum186 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum184 (mem071 Elkies28.K28R070.datum184 hm0) ⟨14201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum185 (mem071 Elkies28.K28R070.datum185 hm1) ⟨14202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum186 (mem071 Elkies28.K28R070.datum186 hm2) ⟨14203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136005

namespace Row136006
local instance : Fact (Nat.Prime 153443) := ⟨Elkies28.K28R070.datum193.prime⟩
noncomputable def split : SplitData 153443 where
  t0 := Elkies28.K28R070.datum193.translatedRoot
  t1 := Elkies28.K28R070.datum194.translatedRoot
  t2 := Elkies28.K28R070.datum195.translatedRoot
  exponent := Elkies28.K28R070.datum193.exponent
  root0 := Elkies28.K28R070.datum193.root
  root1 := Elkies28.K28R070.datum194.root
  root2 := Elkies28.K28R070.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14210, by decide⟩ ⟨14211, by decide⟩ ⟨14212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136006) = [(14210, 2), (14211, 2), (14212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum193 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum194 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum195 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum193 (mem071 Elkies28.K28R070.datum193 hm0) ⟨14210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum194 (mem071 Elkies28.K28R070.datum194 hm1) ⟨14211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum195 (mem071 Elkies28.K28R070.datum195 hm2) ⟨14212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136006

namespace Row136007
local instance : Fact (Nat.Prime 153457) := ⟨Elkies28.K28R070.datum196.prime⟩
noncomputable def split : SplitData 153457 where
  t0 := Elkies28.K28R070.datum196.translatedRoot
  t1 := Elkies28.K28R070.datum197.translatedRoot
  t2 := Elkies28.K28R070.datum198.translatedRoot
  exponent := Elkies28.K28R070.datum196.exponent
  root0 := Elkies28.K28R070.datum196.root
  root1 := Elkies28.K28R070.datum197.root
  root2 := Elkies28.K28R070.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14213, by decide⟩ ⟨14214, by decide⟩ ⟨14215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136007) = [(14213, 2), (14214, 2), (14215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum196 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum197 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum198 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum196 (mem071 Elkies28.K28R070.datum196 hm0) ⟨14213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum197 (mem071 Elkies28.K28R070.datum197 hm1) ⟨14214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R070.datum198 (mem071 Elkies28.K28R070.datum198 hm2) ⟨14215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136007

namespace Row136008
local instance : Fact (Nat.Prime 153469) := ⟨Elkies28.K28R070.datum199.prime⟩
noncomputable def split : SplitData 153469 where
  t0 := Elkies28.K28R070.datum199.translatedRoot
  t1 := Elkies28.K28R071.datum000.translatedRoot
  t2 := Elkies28.K28R071.datum001.translatedRoot
  exponent := Elkies28.K28R070.datum199.exponent
  root0 := Elkies28.K28R070.datum199.root
  root1 := Elkies28.K28R071.datum000.root
  root2 := Elkies28.K28R071.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14216, by decide⟩ ⟨14217, by decide⟩ ⟨14218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136008) = [(14216, 2), (14217, 2), (14218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R070.datum199 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum000 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum001 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R070.datum199 (mem071 Elkies28.K28R070.datum199 hm0) ⟨14216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum000 (mem071 Elkies28.K28R071.datum000 hm1) ⟨14217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum001 (mem071 Elkies28.K28R071.datum001 hm2) ⟨14218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136008

namespace Row136009
local instance : Fact (Nat.Prime 153487) := ⟨Elkies28.K28R071.datum002.prime⟩
noncomputable def split : SplitData 153487 where
  t0 := Elkies28.K28R071.datum002.translatedRoot
  t1 := Elkies28.K28R071.datum003.translatedRoot
  t2 := Elkies28.K28R071.datum004.translatedRoot
  exponent := Elkies28.K28R071.datum002.exponent
  root0 := Elkies28.K28R071.datum002.root
  root1 := Elkies28.K28R071.datum003.root
  root2 := Elkies28.K28R071.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14219, by decide⟩ ⟨14220, by decide⟩ ⟨14221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136009) = [(14219, 2), (14220, 2), (14221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum002 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum003 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum004 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum002 (mem071 Elkies28.K28R071.datum002 hm0) ⟨14219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum003 (mem071 Elkies28.K28R071.datum003 hm1) ⟨14220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum004 (mem071 Elkies28.K28R071.datum004 hm2) ⟨14221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136009

namespace Row136010
local instance : Fact (Nat.Prime 153533) := ⟨Elkies28.K28R071.datum009.prime⟩
noncomputable def split : SplitData 153533 where
  t0 := Elkies28.K28R071.datum009.translatedRoot
  t1 := Elkies28.K28R071.datum010.translatedRoot
  t2 := Elkies28.K28R071.datum011.translatedRoot
  exponent := Elkies28.K28R071.datum009.exponent
  root0 := Elkies28.K28R071.datum009.root
  root1 := Elkies28.K28R071.datum010.root
  root2 := Elkies28.K28R071.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14226, by decide⟩ ⟨14227, by decide⟩ ⟨14228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136010) = [(14226, 2), (14227, 2), (14228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum009 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum010 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum011 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum009 (mem071 Elkies28.K28R071.datum009 hm0) ⟨14226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum010 (mem071 Elkies28.K28R071.datum010 hm1) ⟨14227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum011 (mem071 Elkies28.K28R071.datum011 hm2) ⟨14228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136010

namespace Row136011
local instance : Fact (Nat.Prime 153689) := ⟨Elkies28.K28R071.datum017.prime⟩
noncomputable def split : SplitData 153689 where
  t0 := Elkies28.K28R071.datum017.translatedRoot
  t1 := Elkies28.K28R071.datum018.translatedRoot
  t2 := Elkies28.K28R071.datum019.translatedRoot
  exponent := Elkies28.K28R071.datum017.exponent
  root0 := Elkies28.K28R071.datum017.root
  root1 := Elkies28.K28R071.datum018.root
  root2 := Elkies28.K28R071.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14234, by decide⟩ ⟨14235, by decide⟩ ⟨14236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136011) = [(14234, 2), (14235, 2), (14236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum017 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum018 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum019 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum017 (mem071 Elkies28.K28R071.datum017 hm0) ⟨14234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum018 (mem071 Elkies28.K28R071.datum018 hm1) ⟨14235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum019 (mem071 Elkies28.K28R071.datum019 hm2) ⟨14236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136011

namespace Row136012
local instance : Fact (Nat.Prime 153913) := ⟨Elkies28.K28R071.datum032.prime⟩
noncomputable def split : SplitData 153913 where
  t0 := Elkies28.K28R071.datum032.translatedRoot
  t1 := Elkies28.K28R071.datum033.translatedRoot
  t2 := Elkies28.K28R071.datum034.translatedRoot
  exponent := Elkies28.K28R071.datum032.exponent
  root0 := Elkies28.K28R071.datum032.root
  root1 := Elkies28.K28R071.datum033.root
  root2 := Elkies28.K28R071.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14249, by decide⟩ ⟨14250, by decide⟩ ⟨14251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136012) = [(14249, 2), (14250, 2), (14251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum032 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum033 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum034 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum032 (mem071 Elkies28.K28R071.datum032 hm0) ⟨14249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum033 (mem071 Elkies28.K28R071.datum033 hm1) ⟨14250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum034 (mem071 Elkies28.K28R071.datum034 hm2) ⟨14251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136012

namespace Row136013
local instance : Fact (Nat.Prime 153949) := ⟨Elkies28.K28R071.datum037.prime⟩
noncomputable def split : SplitData 153949 where
  t0 := Elkies28.K28R071.datum037.translatedRoot
  t1 := Elkies28.K28R071.datum038.translatedRoot
  t2 := Elkies28.K28R071.datum039.translatedRoot
  exponent := Elkies28.K28R071.datum037.exponent
  root0 := Elkies28.K28R071.datum037.root
  root1 := Elkies28.K28R071.datum038.root
  root2 := Elkies28.K28R071.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14254, by decide⟩ ⟨14255, by decide⟩ ⟨14256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136013) = [(14254, 2), (14255, 2), (14256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum037 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum038 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum039 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum037 (mem071 Elkies28.K28R071.datum037 hm0) ⟨14254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum038 (mem071 Elkies28.K28R071.datum038 hm1) ⟨14255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum039 (mem071 Elkies28.K28R071.datum039 hm2) ⟨14256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136013

namespace Row136014
local instance : Fact (Nat.Prime 154181) := ⟨Elkies28.K28R071.datum053.prime⟩
noncomputable def split : SplitData 154181 where
  t0 := Elkies28.K28R071.datum053.translatedRoot
  t1 := Elkies28.K28R071.datum054.translatedRoot
  t2 := Elkies28.K28R071.datum055.translatedRoot
  exponent := Elkies28.K28R071.datum053.exponent
  root0 := Elkies28.K28R071.datum053.root
  root1 := Elkies28.K28R071.datum054.root
  root2 := Elkies28.K28R071.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14270, by decide⟩ ⟨14271, by decide⟩ ⟨14272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136014) = [(14270, 2), (14271, 2), (14272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum053 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum054 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum055 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum053 (mem071 Elkies28.K28R071.datum053 hm0) ⟨14270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum054 (mem071 Elkies28.K28R071.datum054 hm1) ⟨14271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum055 (mem071 Elkies28.K28R071.datum055 hm2) ⟨14272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136014

namespace Row136015
local instance : Fact (Nat.Prime 154183) := ⟨Elkies28.K28R071.datum056.prime⟩
noncomputable def split : SplitData 154183 where
  t0 := Elkies28.K28R071.datum056.translatedRoot
  t1 := Elkies28.K28R071.datum057.translatedRoot
  t2 := Elkies28.K28R071.datum058.translatedRoot
  exponent := Elkies28.K28R071.datum056.exponent
  root0 := Elkies28.K28R071.datum056.root
  root1 := Elkies28.K28R071.datum057.root
  root2 := Elkies28.K28R071.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14273, by decide⟩ ⟨14274, by decide⟩ ⟨14275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136015) = [(14273, 2), (14274, 2), (14275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum056 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum057 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum058 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum056 (mem071 Elkies28.K28R071.datum056 hm0) ⟨14273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum057 (mem071 Elkies28.K28R071.datum057 hm1) ⟨14274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum058 (mem071 Elkies28.K28R071.datum058 hm2) ⟨14275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136015

namespace Row136016
local instance : Fact (Nat.Prime 154279) := ⟨Elkies28.K28R071.datum061.prime⟩
noncomputable def split : SplitData 154279 where
  t0 := Elkies28.K28R071.datum061.translatedRoot
  t1 := Elkies28.K28R071.datum062.translatedRoot
  t2 := Elkies28.K28R071.datum063.translatedRoot
  exponent := Elkies28.K28R071.datum061.exponent
  root0 := Elkies28.K28R071.datum061.root
  root1 := Elkies28.K28R071.datum062.root
  root2 := Elkies28.K28R071.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14278, by decide⟩ ⟨14279, by decide⟩ ⟨14280, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136016) = [(14278, 2), (14279, 2), (14280, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum061 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum062 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum063 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum061 (mem071 Elkies28.K28R071.datum061 hm0) ⟨14278, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum062 (mem071 Elkies28.K28R071.datum062 hm1) ⟨14279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum063 (mem071 Elkies28.K28R071.datum063 hm2) ⟨14280, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136016

namespace Row136017
local instance : Fact (Nat.Prime 154667) := ⟨Elkies28.K28R071.datum082.prime⟩
noncomputable def split : SplitData 154667 where
  t0 := Elkies28.K28R071.datum082.translatedRoot
  t1 := Elkies28.K28R071.datum083.translatedRoot
  t2 := Elkies28.K28R071.datum084.translatedRoot
  exponent := Elkies28.K28R071.datum082.exponent
  root0 := Elkies28.K28R071.datum082.root
  root1 := Elkies28.K28R071.datum083.root
  root2 := Elkies28.K28R071.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14299, by decide⟩ ⟨14300, by decide⟩ ⟨14301, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136017) = [(14299, 2), (14300, 2), (14301, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum082 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum083 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum084 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum082 (mem071 Elkies28.K28R071.datum082 hm0) ⟨14299, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum083 (mem071 Elkies28.K28R071.datum083 hm1) ⟨14300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum084 (mem071 Elkies28.K28R071.datum084 hm2) ⟨14301, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136017

namespace Row136018
local instance : Fact (Nat.Prime 154681) := ⟨Elkies28.K28R071.datum086.prime⟩
noncomputable def split : SplitData 154681 where
  t0 := Elkies28.K28R071.datum086.translatedRoot
  t1 := Elkies28.K28R071.datum087.translatedRoot
  t2 := Elkies28.K28R071.datum088.translatedRoot
  exponent := Elkies28.K28R071.datum086.exponent
  root0 := Elkies28.K28R071.datum086.root
  root1 := Elkies28.K28R071.datum087.root
  root2 := Elkies28.K28R071.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14303, by decide⟩ ⟨14304, by decide⟩ ⟨14305, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136018) = [(14303, 2), (14304, 2), (14305, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum086 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum087 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum088 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum086 (mem071 Elkies28.K28R071.datum086 hm0) ⟨14303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum087 (mem071 Elkies28.K28R071.datum087 hm1) ⟨14304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum088 (mem071 Elkies28.K28R071.datum088 hm2) ⟨14305, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136018

namespace Row136019
local instance : Fact (Nat.Prime 154747) := ⟨Elkies28.K28R071.datum092.prime⟩
noncomputable def split : SplitData 154747 where
  t0 := Elkies28.K28R071.datum092.translatedRoot
  t1 := Elkies28.K28R071.datum093.translatedRoot
  t2 := Elkies28.K28R071.datum094.translatedRoot
  exponent := Elkies28.K28R071.datum092.exponent
  root0 := Elkies28.K28R071.datum092.root
  root1 := Elkies28.K28R071.datum093.root
  root2 := Elkies28.K28R071.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14309, by decide⟩ ⟨14310, by decide⟩ ⟨14311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136019) = [(14309, 2), (14310, 2), (14311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum092 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum093 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum094 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum092 (mem071 Elkies28.K28R071.datum092 hm0) ⟨14309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum093 (mem071 Elkies28.K28R071.datum093 hm1) ⟨14310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum094 (mem071 Elkies28.K28R071.datum094 hm2) ⟨14311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136019

namespace Row136020
local instance : Fact (Nat.Prime 154753) := ⟨Elkies28.K28R071.datum095.prime⟩
noncomputable def split : SplitData 154753 where
  t0 := Elkies28.K28R071.datum095.translatedRoot
  t1 := Elkies28.K28R071.datum096.translatedRoot
  t2 := Elkies28.K28R071.datum097.translatedRoot
  exponent := Elkies28.K28R071.datum095.exponent
  root0 := Elkies28.K28R071.datum095.root
  root1 := Elkies28.K28R071.datum096.root
  root2 := Elkies28.K28R071.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14312, by decide⟩ ⟨14313, by decide⟩ ⟨14314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136020) = [(14312, 2), (14313, 2), (14314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum095 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum096 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum097 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum095 (mem071 Elkies28.K28R071.datum095 hm0) ⟨14312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum096 (mem071 Elkies28.K28R071.datum096 hm1) ⟨14313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum097 (mem071 Elkies28.K28R071.datum097 hm2) ⟨14314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136020

namespace Row136021
local instance : Fact (Nat.Prime 154873) := ⟨Elkies28.K28R071.datum103.prime⟩
noncomputable def split : SplitData 154873 where
  t0 := Elkies28.K28R071.datum103.translatedRoot
  t1 := Elkies28.K28R071.datum104.translatedRoot
  t2 := Elkies28.K28R071.datum105.translatedRoot
  exponent := Elkies28.K28R071.datum103.exponent
  root0 := Elkies28.K28R071.datum103.root
  root1 := Elkies28.K28R071.datum104.root
  root2 := Elkies28.K28R071.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14320, by decide⟩ ⟨14321, by decide⟩ ⟨14322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136021) = [(14320, 2), (14321, 2), (14322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum103 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum104 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum105 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum103 (mem071 Elkies28.K28R071.datum103 hm0) ⟨14320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum104 (mem071 Elkies28.K28R071.datum104 hm1) ⟨14321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum105 (mem071 Elkies28.K28R071.datum105 hm2) ⟨14322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136021

namespace Row136022
local instance : Fact (Nat.Prime 154883) := ⟨Elkies28.K28R071.datum106.prime⟩
noncomputable def split : SplitData 154883 where
  t0 := Elkies28.K28R071.datum106.translatedRoot
  t1 := Elkies28.K28R071.datum107.translatedRoot
  t2 := Elkies28.K28R071.datum108.translatedRoot
  exponent := Elkies28.K28R071.datum106.exponent
  root0 := Elkies28.K28R071.datum106.root
  root1 := Elkies28.K28R071.datum107.root
  root2 := Elkies28.K28R071.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14323, by decide⟩ ⟨14324, by decide⟩ ⟨14325, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136022) = [(14323, 2), (14324, 2), (14325, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum106 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum107 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum108 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum106 (mem071 Elkies28.K28R071.datum106 hm0) ⟨14323, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum107 (mem071 Elkies28.K28R071.datum107 hm1) ⟨14324, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum108 (mem071 Elkies28.K28R071.datum108 hm2) ⟨14325, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136022

namespace Row136023
local instance : Fact (Nat.Prime 154981) := ⟨Elkies28.K28R071.datum113.prime⟩
noncomputable def split : SplitData 154981 where
  t0 := Elkies28.K28R071.datum113.translatedRoot
  t1 := Elkies28.K28R071.datum114.translatedRoot
  t2 := Elkies28.K28R071.datum115.translatedRoot
  exponent := Elkies28.K28R071.datum113.exponent
  root0 := Elkies28.K28R071.datum113.root
  root1 := Elkies28.K28R071.datum114.root
  root2 := Elkies28.K28R071.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14330, by decide⟩ ⟨14331, by decide⟩ ⟨14332, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136023) = [(14330, 2), (14331, 2), (14332, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum113 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum114 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum115 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum113 (mem071 Elkies28.K28R071.datum113 hm0) ⟨14330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum114 (mem071 Elkies28.K28R071.datum114 hm1) ⟨14331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum115 (mem071 Elkies28.K28R071.datum115 hm2) ⟨14332, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136023

namespace Row136024
local instance : Fact (Nat.Prime 154991) := ⟨Elkies28.K28R071.datum116.prime⟩
noncomputable def split : SplitData 154991 where
  t0 := Elkies28.K28R071.datum116.translatedRoot
  t1 := Elkies28.K28R071.datum117.translatedRoot
  t2 := Elkies28.K28R071.datum118.translatedRoot
  exponent := Elkies28.K28R071.datum116.exponent
  root0 := Elkies28.K28R071.datum116.root
  root1 := Elkies28.K28R071.datum117.root
  root2 := Elkies28.K28R071.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14333, by decide⟩ ⟨14334, by decide⟩ ⟨14335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136024) = [(14333, 2), (14334, 2), (14335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum116 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum117 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum118 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum116 (mem071 Elkies28.K28R071.datum116 hm0) ⟨14333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum117 (mem071 Elkies28.K28R071.datum117 hm1) ⟨14334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum118 (mem071 Elkies28.K28R071.datum118 hm2) ⟨14335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136024

namespace Row136025
local instance : Fact (Nat.Prime 155069) := ⟨Elkies28.K28R071.datum124.prime⟩
noncomputable def split : SplitData 155069 where
  t0 := Elkies28.K28R071.datum124.translatedRoot
  t1 := Elkies28.K28R071.datum125.translatedRoot
  t2 := Elkies28.K28R071.datum126.translatedRoot
  exponent := Elkies28.K28R071.datum124.exponent
  root0 := Elkies28.K28R071.datum124.root
  root1 := Elkies28.K28R071.datum125.root
  root2 := Elkies28.K28R071.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14341, by decide⟩ ⟨14342, by decide⟩ ⟨14343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136025) = [(14341, 2), (14342, 2), (14343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum124 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum125 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum126 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum124 (mem071 Elkies28.K28R071.datum124 hm0) ⟨14341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum125 (mem071 Elkies28.K28R071.datum125 hm1) ⟨14342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum126 (mem071 Elkies28.K28R071.datum126 hm2) ⟨14343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136025

namespace Row136026
local instance : Fact (Nat.Prime 155087) := ⟨Elkies28.K28R071.datum128.prime⟩
noncomputable def split : SplitData 155087 where
  t0 := Elkies28.K28R071.datum128.translatedRoot
  t1 := Elkies28.K28R071.datum129.translatedRoot
  t2 := Elkies28.K28R071.datum130.translatedRoot
  exponent := Elkies28.K28R071.datum128.exponent
  root0 := Elkies28.K28R071.datum128.root
  root1 := Elkies28.K28R071.datum129.root
  root2 := Elkies28.K28R071.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14345, by decide⟩ ⟨14346, by decide⟩ ⟨14347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136026) = [(14345, 2), (14346, 2), (14347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum128 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum129 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum130 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum128 (mem071 Elkies28.K28R071.datum128 hm0) ⟨14345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum129 (mem071 Elkies28.K28R071.datum129 hm1) ⟨14346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum130 (mem071 Elkies28.K28R071.datum130 hm2) ⟨14347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136026

namespace Row136027
local instance : Fact (Nat.Prime 155423) := ⟨Elkies28.K28R071.datum148.prime⟩
noncomputable def split : SplitData 155423 where
  t0 := Elkies28.K28R071.datum148.translatedRoot
  t1 := Elkies28.K28R071.datum149.translatedRoot
  t2 := Elkies28.K28R071.datum150.translatedRoot
  exponent := Elkies28.K28R071.datum148.exponent
  root0 := Elkies28.K28R071.datum148.root
  root1 := Elkies28.K28R071.datum149.root
  root2 := Elkies28.K28R071.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14365, by decide⟩ ⟨14366, by decide⟩ ⟨14367, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136027) = [(14365, 2), (14366, 2), (14367, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum148 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum149 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum150 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum148 (mem071 Elkies28.K28R071.datum148 hm0) ⟨14365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum149 (mem071 Elkies28.K28R071.datum149 hm1) ⟨14366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum150 (mem071 Elkies28.K28R071.datum150 hm2) ⟨14367, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136027

namespace Row136028
local instance : Fact (Nat.Prime 155539) := ⟨Elkies28.K28R071.datum152.prime⟩
noncomputable def split : SplitData 155539 where
  t0 := Elkies28.K28R071.datum152.translatedRoot
  t1 := Elkies28.K28R071.datum153.translatedRoot
  t2 := Elkies28.K28R071.datum154.translatedRoot
  exponent := Elkies28.K28R071.datum152.exponent
  root0 := Elkies28.K28R071.datum152.root
  root1 := Elkies28.K28R071.datum153.root
  root2 := Elkies28.K28R071.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14369, by decide⟩ ⟨14370, by decide⟩ ⟨14371, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136028) = [(14369, 2), (14370, 2), (14371, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum152 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum153 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum154 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum152 (mem071 Elkies28.K28R071.datum152 hm0) ⟨14369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum153 (mem071 Elkies28.K28R071.datum153 hm1) ⟨14370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum154 (mem071 Elkies28.K28R071.datum154 hm2) ⟨14371, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136028

namespace Row136029
local instance : Fact (Nat.Prime 155581) := ⟨Elkies28.K28R071.datum157.prime⟩
noncomputable def split : SplitData 155581 where
  t0 := Elkies28.K28R071.datum157.translatedRoot
  t1 := Elkies28.K28R071.datum158.translatedRoot
  t2 := Elkies28.K28R071.datum159.translatedRoot
  exponent := Elkies28.K28R071.datum157.exponent
  root0 := Elkies28.K28R071.datum157.root
  root1 := Elkies28.K28R071.datum158.root
  root2 := Elkies28.K28R071.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14374, by decide⟩ ⟨14375, by decide⟩ ⟨14376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136029) = [(14374, 2), (14375, 2), (14376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum157 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum158 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum159 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum157 (mem071 Elkies28.K28R071.datum157 hm0) ⟨14374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum158 (mem071 Elkies28.K28R071.datum158 hm1) ⟨14375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum159 (mem071 Elkies28.K28R071.datum159 hm2) ⟨14376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136029

namespace Row136030
local instance : Fact (Nat.Prime 155627) := ⟨Elkies28.K28R071.datum161.prime⟩
noncomputable def split : SplitData 155627 where
  t0 := Elkies28.K28R071.datum161.translatedRoot
  t1 := Elkies28.K28R071.datum162.translatedRoot
  t2 := Elkies28.K28R071.datum163.translatedRoot
  exponent := Elkies28.K28R071.datum161.exponent
  root0 := Elkies28.K28R071.datum161.root
  root1 := Elkies28.K28R071.datum162.root
  root2 := Elkies28.K28R071.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14378, by decide⟩ ⟨14379, by decide⟩ ⟨14380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136030) = [(14378, 2), (14379, 2), (14380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum161 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum162 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum163 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum161 (mem071 Elkies28.K28R071.datum161 hm0) ⟨14378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum162 (mem071 Elkies28.K28R071.datum162 hm1) ⟨14379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum163 (mem071 Elkies28.K28R071.datum163 hm2) ⟨14380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136030

namespace Row136031
local instance : Fact (Nat.Prime 155717) := ⟨Elkies28.K28R071.datum167.prime⟩
noncomputable def split : SplitData 155717 where
  t0 := Elkies28.K28R071.datum167.translatedRoot
  t1 := Elkies28.K28R071.datum168.translatedRoot
  t2 := Elkies28.K28R071.datum169.translatedRoot
  exponent := Elkies28.K28R071.datum167.exponent
  root0 := Elkies28.K28R071.datum167.root
  root1 := Elkies28.K28R071.datum168.root
  root2 := Elkies28.K28R071.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14384, by decide⟩ ⟨14385, by decide⟩ ⟨14386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136031) = [(14384, 2), (14385, 2), (14386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum167 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum168 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum169 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum167 (mem071 Elkies28.K28R071.datum167 hm0) ⟨14384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum168 (mem071 Elkies28.K28R071.datum168 hm1) ⟨14385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum169 (mem071 Elkies28.K28R071.datum169 hm2) ⟨14386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136031

namespace Row136032
local instance : Fact (Nat.Prime 155719) := ⟨Elkies28.K28R071.datum170.prime⟩
noncomputable def split : SplitData 155719 where
  t0 := Elkies28.K28R071.datum170.translatedRoot
  t1 := Elkies28.K28R071.datum171.translatedRoot
  t2 := Elkies28.K28R071.datum172.translatedRoot
  exponent := Elkies28.K28R071.datum170.exponent
  root0 := Elkies28.K28R071.datum170.root
  root1 := Elkies28.K28R071.datum171.root
  root2 := Elkies28.K28R071.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14387, by decide⟩ ⟨14388, by decide⟩ ⟨14389, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136032) = [(14387, 2), (14388, 2), (14389, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum170 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum171 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum172 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum170 (mem071 Elkies28.K28R071.datum170 hm0) ⟨14387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum171 (mem071 Elkies28.K28R071.datum171 hm1) ⟨14388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum172 (mem071 Elkies28.K28R071.datum172 hm2) ⟨14389, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136032

namespace Row136033
local instance : Fact (Nat.Prime 155731) := ⟨Elkies28.K28R071.datum173.prime⟩
noncomputable def split : SplitData 155731 where
  t0 := Elkies28.K28R071.datum173.translatedRoot
  t1 := Elkies28.K28R071.datum174.translatedRoot
  t2 := Elkies28.K28R071.datum175.translatedRoot
  exponent := Elkies28.K28R071.datum173.exponent
  root0 := Elkies28.K28R071.datum173.root
  root1 := Elkies28.K28R071.datum174.root
  root2 := Elkies28.K28R071.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14390, by decide⟩ ⟨14391, by decide⟩ ⟨14392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136033) = [(14390, 2), (14391, 2), (14392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum173 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum174 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum175 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum173 (mem071 Elkies28.K28R071.datum173 hm0) ⟨14390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum174 (mem071 Elkies28.K28R071.datum174 hm1) ⟨14391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum175 (mem071 Elkies28.K28R071.datum175 hm2) ⟨14392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136033

namespace Row136034
local instance : Fact (Nat.Prime 155797) := ⟨Elkies28.K28R071.datum179.prime⟩
noncomputable def split : SplitData 155797 where
  t0 := Elkies28.K28R071.datum179.translatedRoot
  t1 := Elkies28.K28R071.datum180.translatedRoot
  t2 := Elkies28.K28R071.datum181.translatedRoot
  exponent := Elkies28.K28R071.datum179.exponent
  root0 := Elkies28.K28R071.datum179.root
  root1 := Elkies28.K28R071.datum180.root
  root2 := Elkies28.K28R071.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14396, by decide⟩ ⟨14397, by decide⟩ ⟨14398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136034) = [(14396, 2), (14397, 2), (14398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum179 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum180 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum181 ∈ Elkies28.K28C071.rawData := by simp [Elkies28.K28C071.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum179 (mem071 Elkies28.K28R071.datum179 hm0) ⟨14396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum180 (mem071 Elkies28.K28R071.datum180 hm1) ⟨14397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum181 (mem071 Elkies28.K28R071.datum181 hm2) ⟨14398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136034

namespace Row136035
local instance : Fact (Nat.Prime 156127) := ⟨Elkies28.K28R071.datum196.prime⟩
noncomputable def split : SplitData 156127 where
  t0 := Elkies28.K28R071.datum196.translatedRoot
  t1 := Elkies28.K28R071.datum197.translatedRoot
  t2 := Elkies28.K28R071.datum198.translatedRoot
  exponent := Elkies28.K28R071.datum196.exponent
  root0 := Elkies28.K28R071.datum196.root
  root1 := Elkies28.K28R071.datum197.root
  root2 := Elkies28.K28R071.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14413, by decide⟩ ⟨14414, by decide⟩ ⟨14415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136035) = [(14413, 2), (14414, 2), (14415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum196 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum197 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum198 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum196 (mem072 Elkies28.K28R071.datum196 hm0) ⟨14413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum197 (mem072 Elkies28.K28R071.datum197 hm1) ⟨14414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R071.datum198 (mem072 Elkies28.K28R071.datum198 hm2) ⟨14415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136035

namespace Row136036
local instance : Fact (Nat.Prime 156131) := ⟨Elkies28.K28R071.datum199.prime⟩
noncomputable def split : SplitData 156131 where
  t0 := Elkies28.K28R071.datum199.translatedRoot
  t1 := Elkies28.K28R072.datum000.translatedRoot
  t2 := Elkies28.K28R072.datum001.translatedRoot
  exponent := Elkies28.K28R071.datum199.exponent
  root0 := Elkies28.K28R071.datum199.root
  root1 := Elkies28.K28R072.datum000.root
  root2 := Elkies28.K28R072.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14416, by decide⟩ ⟨14417, by decide⟩ ⟨14418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136036) = [(14416, 2), (14417, 2), (14418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R071.datum199 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum000 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum001 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R071.datum199 (mem072 Elkies28.K28R071.datum199 hm0) ⟨14416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum000 (mem072 Elkies28.K28R072.datum000 hm1) ⟨14417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum001 (mem072 Elkies28.K28R072.datum001 hm2) ⟨14418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136036

namespace Row136037
local instance : Fact (Nat.Prime 156227) := ⟨Elkies28.K28R072.datum004.prime⟩
noncomputable def split : SplitData 156227 where
  t0 := Elkies28.K28R072.datum004.translatedRoot
  t1 := Elkies28.K28R072.datum005.translatedRoot
  t2 := Elkies28.K28R072.datum006.translatedRoot
  exponent := Elkies28.K28R072.datum004.exponent
  root0 := Elkies28.K28R072.datum004.root
  root1 := Elkies28.K28R072.datum005.root
  root2 := Elkies28.K28R072.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14421, by decide⟩ ⟨14422, by decide⟩ ⟨14423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136037) = [(14421, 2), (14422, 2), (14423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum004 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum005 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum006 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum004 (mem072 Elkies28.K28R072.datum004 hm0) ⟨14421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum005 (mem072 Elkies28.K28R072.datum005 hm1) ⟨14422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum006 (mem072 Elkies28.K28R072.datum006 hm2) ⟨14423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136037

namespace Row136038
local instance : Fact (Nat.Prime 156241) := ⟨Elkies28.K28R072.datum007.prime⟩
noncomputable def split : SplitData 156241 where
  t0 := Elkies28.K28R072.datum007.translatedRoot
  t1 := Elkies28.K28R072.datum008.translatedRoot
  t2 := Elkies28.K28R072.datum009.translatedRoot
  exponent := Elkies28.K28R072.datum007.exponent
  root0 := Elkies28.K28R072.datum007.root
  root1 := Elkies28.K28R072.datum008.root
  root2 := Elkies28.K28R072.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14424, by decide⟩ ⟨14425, by decide⟩ ⟨14426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136038) = [(14424, 2), (14425, 2), (14426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum007 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum008 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum009 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum007 (mem072 Elkies28.K28R072.datum007 hm0) ⟨14424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum008 (mem072 Elkies28.K28R072.datum008 hm1) ⟨14425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum009 (mem072 Elkies28.K28R072.datum009 hm2) ⟨14426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136038

namespace Row136039
local instance : Fact (Nat.Prime 156253) := ⟨Elkies28.K28R072.datum010.prime⟩
noncomputable def split : SplitData 156253 where
  t0 := Elkies28.K28R072.datum010.translatedRoot
  t1 := Elkies28.K28R072.datum011.translatedRoot
  t2 := Elkies28.K28R072.datum012.translatedRoot
  exponent := Elkies28.K28R072.datum010.exponent
  root0 := Elkies28.K28R072.datum010.root
  root1 := Elkies28.K28R072.datum011.root
  root2 := Elkies28.K28R072.datum012.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14427, by decide⟩ ⟨14428, by decide⟩ ⟨14429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136039) = [(14427, 2), (14428, 2), (14429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum010 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum011 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum012 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum010 (mem072 Elkies28.K28R072.datum010 hm0) ⟨14427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum011 (mem072 Elkies28.K28R072.datum011 hm1) ⟨14428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum012 (mem072 Elkies28.K28R072.datum012 hm2) ⟨14429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136039

namespace Row136040
local instance : Fact (Nat.Prime 156269) := ⟨Elkies28.K28R072.datum013.prime⟩
noncomputable def split : SplitData 156269 where
  t0 := Elkies28.K28R072.datum013.translatedRoot
  t1 := Elkies28.K28R072.datum014.translatedRoot
  t2 := Elkies28.K28R072.datum015.translatedRoot
  exponent := Elkies28.K28R072.datum013.exponent
  root0 := Elkies28.K28R072.datum013.root
  root1 := Elkies28.K28R072.datum014.root
  root2 := Elkies28.K28R072.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14430, by decide⟩ ⟨14431, by decide⟩ ⟨14432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136040) = [(14430, 2), (14431, 2), (14432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum013 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum014 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum015 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum013 (mem072 Elkies28.K28R072.datum013 hm0) ⟨14430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum014 (mem072 Elkies28.K28R072.datum014 hm1) ⟨14431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum015 (mem072 Elkies28.K28R072.datum015 hm2) ⟨14432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136040

namespace Row136041
local instance : Fact (Nat.Prime 156361) := ⟨Elkies28.K28R072.datum019.prime⟩
noncomputable def split : SplitData 156361 where
  t0 := Elkies28.K28R072.datum019.translatedRoot
  t1 := Elkies28.K28R072.datum020.translatedRoot
  t2 := Elkies28.K28R072.datum021.translatedRoot
  exponent := Elkies28.K28R072.datum019.exponent
  root0 := Elkies28.K28R072.datum019.root
  root1 := Elkies28.K28R072.datum020.root
  root2 := Elkies28.K28R072.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14436, by decide⟩ ⟨14437, by decide⟩ ⟨14438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136041) = [(14436, 2), (14437, 2), (14438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum019 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum020 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum021 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum019 (mem072 Elkies28.K28R072.datum019 hm0) ⟨14436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum020 (mem072 Elkies28.K28R072.datum020 hm1) ⟨14437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum021 (mem072 Elkies28.K28R072.datum021 hm2) ⟨14438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136041

namespace Row136042
local instance : Fact (Nat.Prime 156491) := ⟨Elkies28.K28R072.datum025.prime⟩
noncomputable def split : SplitData 156491 where
  t0 := Elkies28.K28R072.datum025.translatedRoot
  t1 := Elkies28.K28R072.datum026.translatedRoot
  t2 := Elkies28.K28R072.datum027.translatedRoot
  exponent := Elkies28.K28R072.datum025.exponent
  root0 := Elkies28.K28R072.datum025.root
  root1 := Elkies28.K28R072.datum026.root
  root2 := Elkies28.K28R072.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14442, by decide⟩ ⟨14443, by decide⟩ ⟨14444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136042) = [(14442, 2), (14443, 2), (14444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum025 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum026 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum027 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum025 (mem072 Elkies28.K28R072.datum025 hm0) ⟨14442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum026 (mem072 Elkies28.K28R072.datum026 hm1) ⟨14443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum027 (mem072 Elkies28.K28R072.datum027 hm2) ⟨14444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136042

namespace Row136043
local instance : Fact (Nat.Prime 156593) := ⟨Elkies28.K28R072.datum032.prime⟩
noncomputable def split : SplitData 156593 where
  t0 := Elkies28.K28R072.datum032.translatedRoot
  t1 := Elkies28.K28R072.datum033.translatedRoot
  t2 := Elkies28.K28R072.datum034.translatedRoot
  exponent := Elkies28.K28R072.datum032.exponent
  root0 := Elkies28.K28R072.datum032.root
  root1 := Elkies28.K28R072.datum033.root
  root2 := Elkies28.K28R072.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14449, by decide⟩ ⟨14450, by decide⟩ ⟨14451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136043) = [(14449, 2), (14450, 2), (14451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum032 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum033 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum034 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum032 (mem072 Elkies28.K28R072.datum032 hm0) ⟨14449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum033 (mem072 Elkies28.K28R072.datum033 hm1) ⟨14450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum034 (mem072 Elkies28.K28R072.datum034 hm2) ⟨14451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136043

namespace Row136044
local instance : Fact (Nat.Prime 156659) := ⟨Elkies28.K28R072.datum039.prime⟩
noncomputable def split : SplitData 156659 where
  t0 := Elkies28.K28R072.datum039.translatedRoot
  t1 := Elkies28.K28R072.datum040.translatedRoot
  t2 := Elkies28.K28R072.datum041.translatedRoot
  exponent := Elkies28.K28R072.datum039.exponent
  root0 := Elkies28.K28R072.datum039.root
  root1 := Elkies28.K28R072.datum040.root
  root2 := Elkies28.K28R072.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14456, by decide⟩ ⟨14457, by decide⟩ ⟨14458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136044) = [(14456, 2), (14457, 2), (14458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum039 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum040 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum041 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum039 (mem072 Elkies28.K28R072.datum039 hm0) ⟨14456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum040 (mem072 Elkies28.K28R072.datum040 hm1) ⟨14457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum041 (mem072 Elkies28.K28R072.datum041 hm2) ⟨14458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136044

namespace Row136045
local instance : Fact (Nat.Prime 156703) := ⟨Elkies28.K28R072.datum045.prime⟩
noncomputable def split : SplitData 156703 where
  t0 := Elkies28.K28R072.datum045.translatedRoot
  t1 := Elkies28.K28R072.datum046.translatedRoot
  t2 := Elkies28.K28R072.datum047.translatedRoot
  exponent := Elkies28.K28R072.datum045.exponent
  root0 := Elkies28.K28R072.datum045.root
  root1 := Elkies28.K28R072.datum046.root
  root2 := Elkies28.K28R072.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14462, by decide⟩ ⟨14463, by decide⟩ ⟨14464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136045) = [(14462, 2), (14463, 2), (14464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum045 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum046 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum047 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum045 (mem072 Elkies28.K28R072.datum045 hm0) ⟨14462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum046 (mem072 Elkies28.K28R072.datum046 hm1) ⟨14463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum047 (mem072 Elkies28.K28R072.datum047 hm2) ⟨14464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136045

namespace Row136046
local instance : Fact (Nat.Prime 156727) := ⟨Elkies28.K28R072.datum050.prime⟩
noncomputable def split : SplitData 156727 where
  t0 := Elkies28.K28R072.datum050.translatedRoot
  t1 := Elkies28.K28R072.datum051.translatedRoot
  t2 := Elkies28.K28R072.datum052.translatedRoot
  exponent := Elkies28.K28R072.datum050.exponent
  root0 := Elkies28.K28R072.datum050.root
  root1 := Elkies28.K28R072.datum051.root
  root2 := Elkies28.K28R072.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14467, by decide⟩ ⟨14468, by decide⟩ ⟨14469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136046) = [(14467, 2), (14468, 2), (14469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum050 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum051 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum052 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum050 (mem072 Elkies28.K28R072.datum050 hm0) ⟨14467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum051 (mem072 Elkies28.K28R072.datum051 hm1) ⟨14468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum052 (mem072 Elkies28.K28R072.datum052 hm2) ⟨14469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136046

namespace Row136047
local instance : Fact (Nat.Prime 156799) := ⟨Elkies28.K28R072.datum055.prime⟩
noncomputable def split : SplitData 156799 where
  t0 := Elkies28.K28R072.datum055.translatedRoot
  t1 := Elkies28.K28R072.datum056.translatedRoot
  t2 := Elkies28.K28R072.datum057.translatedRoot
  exponent := Elkies28.K28R072.datum055.exponent
  root0 := Elkies28.K28R072.datum055.root
  root1 := Elkies28.K28R072.datum056.root
  root2 := Elkies28.K28R072.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 136047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨14472, by decide⟩ ⟨14473, by decide⟩ ⟨14474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 136047) = [(14472, 2), (14473, 2), (14474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum055 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum056 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R072.datum057 ∈ Elkies28.K28C072.rawData := by simp [Elkies28.K28C072.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R072.datum055 (mem072 Elkies28.K28R072.datum055 hm0) ⟨14472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum056 (mem072 Elkies28.K28R072.datum056 hm1) ⟨14473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R072.datum057 (mem072 Elkies28.K28R072.datum057 hm2) ⟨14474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row136047

def part000 : List (Fin 149155) := [rowFin 135948, rowFin 135949, rowFin 135950, rowFin 135951, rowFin 135952, rowFin 135953, rowFin 135954, rowFin 135955, rowFin 135956, rowFin 135957]

def part001 : List (Fin 149155) := [rowFin 135958, rowFin 135959, rowFin 135960, rowFin 135961, rowFin 135962, rowFin 135963, rowFin 135964, rowFin 135965, rowFin 135966, rowFin 135967]

def part002 : List (Fin 149155) := [rowFin 135968, rowFin 135969, rowFin 135970, rowFin 135971, rowFin 135972, rowFin 135973, rowFin 135974, rowFin 135975, rowFin 135976, rowFin 135977]

def part003 : List (Fin 149155) := [rowFin 135978, rowFin 135979, rowFin 135980, rowFin 135981, rowFin 135982, rowFin 135983, rowFin 135984, rowFin 135985, rowFin 135986, rowFin 135987]

def part004 : List (Fin 149155) := [rowFin 135988, rowFin 135989, rowFin 135990, rowFin 135991, rowFin 135992, rowFin 135993, rowFin 135994, rowFin 135995, rowFin 135996, rowFin 135997]

def part005 : List (Fin 149155) := [rowFin 135998, rowFin 135999, rowFin 136000, rowFin 136001, rowFin 136002, rowFin 136003, rowFin 136004, rowFin 136005, rowFin 136006, rowFin 136007]

def part006 : List (Fin 149155) := [rowFin 136008, rowFin 136009, rowFin 136010, rowFin 136011, rowFin 136012, rowFin 136013, rowFin 136014, rowFin 136015, rowFin 136016, rowFin 136017]

def part007 : List (Fin 149155) := [rowFin 136018, rowFin 136019, rowFin 136020, rowFin 136021, rowFin 136022, rowFin 136023, rowFin 136024, rowFin 136025, rowFin 136026, rowFin 136027]

def part008 : List (Fin 149155) := [rowFin 136028, rowFin 136029, rowFin 136030, rowFin 136031, rowFin 136032, rowFin 136033, rowFin 136034, rowFin 136035, rowFin 136036, rowFin 136037]

def part009 : List (Fin 149155) := [rowFin 136038, rowFin 136039, rowFin 136040, rowFin 136041, rowFin 136042, rowFin 136043, rowFin 136044, rowFin 136045, rowFin 136046, rowFin 136047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135948.done (And.intro Row135949.done (And.intro Row135950.done (And.intro Row135951.done (And.intro Row135952.done (And.intro Row135953.done (And.intro Row135954.done (And.intro Row135955.done (And.intro Row135956.done (Row135957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135958.done (And.intro Row135959.done (And.intro Row135960.done (And.intro Row135961.done (And.intro Row135962.done (And.intro Row135963.done (And.intro Row135964.done (And.intro Row135965.done (And.intro Row135966.done (Row135967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135968.done (And.intro Row135969.done (And.intro Row135970.done (And.intro Row135971.done (And.intro Row135972.done (And.intro Row135973.done (And.intro Row135974.done (And.intro Row135975.done (And.intro Row135976.done (Row135977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135978.done (And.intro Row135979.done (And.intro Row135980.done (And.intro Row135981.done (And.intro Row135982.done (And.intro Row135983.done (And.intro Row135984.done (And.intro Row135985.done (And.intro Row135986.done (Row135987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135988.done (And.intro Row135989.done (And.intro Row135990.done (And.intro Row135991.done (And.intro Row135992.done (And.intro Row135993.done (And.intro Row135994.done (And.intro Row135995.done (And.intro Row135996.done (Row135997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135998.done (And.intro Row135999.done (And.intro Row136000.done (And.intro Row136001.done (And.intro Row136002.done (And.intro Row136003.done (And.intro Row136004.done (And.intro Row136005.done (And.intro Row136006.done (Row136007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136008.done (And.intro Row136009.done (And.intro Row136010.done (And.intro Row136011.done (And.intro Row136012.done (And.intro Row136013.done (And.intro Row136014.done (And.intro Row136015.done (And.intro Row136016.done (Row136017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136018.done (And.intro Row136019.done (And.intro Row136020.done (And.intro Row136021.done (And.intro Row136022.done (And.intro Row136023.done (And.intro Row136024.done (And.intro Row136025.done (And.intro Row136026.done (Row136027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136028.done (And.intro Row136029.done (And.intro Row136030.done (And.intro Row136031.done (And.intro Row136032.done (And.intro Row136033.done (And.intro Row136034.done (And.intro Row136035.done (And.intro Row136036.done (Row136037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row136038.done (And.intro Row136039.done (And.intro Row136040.done (And.intro Row136041.done (And.intro Row136042.done (And.intro Row136043.done (And.intro Row136044.done (And.intro Row136045.done (And.intro Row136046.done (Row136047.done)))))))))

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
end Elkies28.ScalarShards.G024
