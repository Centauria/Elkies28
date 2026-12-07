import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q036
import roots.K28Q037

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G054
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem159 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C159.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))))

private lemma mem160 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C160.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))

private lemma mem161 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C161.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem162 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C162.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N020.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

namespace Row138948
local instance : Fact (Nat.Prime 375103) := ⟨Elkies28.K28Q036.datum063.prime⟩
noncomputable def split : SplitData 375103 where
  t0 := Elkies28.K28Q036.datum063.translatedRoot
  t1 := Elkies28.K28Q036.datum064.translatedRoot
  t2 := Elkies28.K28Q036.datum065.translatedRoot
  exponent := Elkies28.K28Q036.datum063.exponent
  root0 := Elkies28.K28Q036.datum063.root
  root1 := Elkies28.K28Q036.datum064.root
  root2 := Elkies28.K28Q036.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31880, by decide⟩ ⟨31881, by decide⟩ ⟨31882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138948) = [(31880, 2), (31881, 2), (31882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum063 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum064 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum065 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum063 (mem159 Elkies28.K28Q036.datum063 hm0) ⟨31880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum064 (mem159 Elkies28.K28Q036.datum064 hm1) ⟨31881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum065 (mem159 Elkies28.K28Q036.datum065 hm2) ⟨31882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138948

namespace Row138949
local instance : Fact (Nat.Prime 375367) := ⟨Elkies28.K28Q036.datum077.prime⟩
noncomputable def split : SplitData 375367 where
  t0 := Elkies28.K28Q036.datum077.translatedRoot
  t1 := Elkies28.K28Q036.datum078.translatedRoot
  t2 := Elkies28.K28Q036.datum079.translatedRoot
  exponent := Elkies28.K28Q036.datum077.exponent
  root0 := Elkies28.K28Q036.datum077.root
  root1 := Elkies28.K28Q036.datum078.root
  root2 := Elkies28.K28Q036.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31894, by decide⟩ ⟨31895, by decide⟩ ⟨31896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138949) = [(31894, 2), (31895, 2), (31896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum077 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum078 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum079 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum077 (mem159 Elkies28.K28Q036.datum077 hm0) ⟨31894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum078 (mem159 Elkies28.K28Q036.datum078 hm1) ⟨31895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum079 (mem159 Elkies28.K28Q036.datum079 hm2) ⟨31896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138949

namespace Row138950
local instance : Fact (Nat.Prime 375407) := ⟨Elkies28.K28Q036.datum083.prime⟩
noncomputable def split : SplitData 375407 where
  t0 := Elkies28.K28Q036.datum083.translatedRoot
  t1 := Elkies28.K28Q036.datum084.translatedRoot
  t2 := Elkies28.K28Q036.datum085.translatedRoot
  exponent := Elkies28.K28Q036.datum083.exponent
  root0 := Elkies28.K28Q036.datum083.root
  root1 := Elkies28.K28Q036.datum084.root
  root2 := Elkies28.K28Q036.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31900, by decide⟩ ⟨31901, by decide⟩ ⟨31902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138950) = [(31900, 2), (31901, 2), (31902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum083 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum084 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum085 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum083 (mem159 Elkies28.K28Q036.datum083 hm0) ⟨31900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum084 (mem159 Elkies28.K28Q036.datum084 hm1) ⟨31901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum085 (mem159 Elkies28.K28Q036.datum085 hm2) ⟨31902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138950

namespace Row138951
local instance : Fact (Nat.Prime 375523) := ⟨Elkies28.K28Q036.datum092.prime⟩
noncomputable def split : SplitData 375523 where
  t0 := Elkies28.K28Q036.datum092.translatedRoot
  t1 := Elkies28.K28Q036.datum093.translatedRoot
  t2 := Elkies28.K28Q036.datum094.translatedRoot
  exponent := Elkies28.K28Q036.datum092.exponent
  root0 := Elkies28.K28Q036.datum092.root
  root1 := Elkies28.K28Q036.datum093.root
  root2 := Elkies28.K28Q036.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31909, by decide⟩ ⟨31910, by decide⟩ ⟨31911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138951) = [(31909, 2), (31910, 2), (31911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum092 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum093 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum094 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum092 (mem159 Elkies28.K28Q036.datum092 hm0) ⟨31909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum093 (mem159 Elkies28.K28Q036.datum093 hm1) ⟨31910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum094 (mem159 Elkies28.K28Q036.datum094 hm2) ⟨31911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138951

namespace Row138952
local instance : Fact (Nat.Prime 375527) := ⟨Elkies28.K28Q036.datum095.prime⟩
noncomputable def split : SplitData 375527 where
  t0 := Elkies28.K28Q036.datum095.translatedRoot
  t1 := Elkies28.K28Q036.datum096.translatedRoot
  t2 := Elkies28.K28Q036.datum097.translatedRoot
  exponent := Elkies28.K28Q036.datum095.exponent
  root0 := Elkies28.K28Q036.datum095.root
  root1 := Elkies28.K28Q036.datum096.root
  root2 := Elkies28.K28Q036.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31912, by decide⟩ ⟨31913, by decide⟩ ⟨31914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138952) = [(31912, 2), (31913, 2), (31914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum095 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum096 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum097 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum095 (mem159 Elkies28.K28Q036.datum095 hm0) ⟨31912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum096 (mem159 Elkies28.K28Q036.datum096 hm1) ⟨31913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum097 (mem159 Elkies28.K28Q036.datum097 hm2) ⟨31914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138952

namespace Row138953
local instance : Fact (Nat.Prime 375553) := ⟨Elkies28.K28Q036.datum099.prime⟩
noncomputable def split : SplitData 375553 where
  t0 := Elkies28.K28Q036.datum099.translatedRoot
  t1 := Elkies28.K28Q036.datum100.translatedRoot
  t2 := Elkies28.K28Q036.datum101.translatedRoot
  exponent := Elkies28.K28Q036.datum099.exponent
  root0 := Elkies28.K28Q036.datum099.root
  root1 := Elkies28.K28Q036.datum100.root
  root2 := Elkies28.K28Q036.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31916, by decide⟩ ⟨31917, by decide⟩ ⟨31918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138953) = [(31916, 2), (31917, 2), (31918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum099 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum100 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum101 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum099 (mem159 Elkies28.K28Q036.datum099 hm0) ⟨31916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum100 (mem159 Elkies28.K28Q036.datum100 hm1) ⟨31917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum101 (mem159 Elkies28.K28Q036.datum101 hm2) ⟨31918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138953

namespace Row138954
local instance : Fact (Nat.Prime 375643) := ⟨Elkies28.K28Q036.datum108.prime⟩
noncomputable def split : SplitData 375643 where
  t0 := Elkies28.K28Q036.datum108.translatedRoot
  t1 := Elkies28.K28Q036.datum109.translatedRoot
  t2 := Elkies28.K28Q036.datum110.translatedRoot
  exponent := Elkies28.K28Q036.datum108.exponent
  root0 := Elkies28.K28Q036.datum108.root
  root1 := Elkies28.K28Q036.datum109.root
  root2 := Elkies28.K28Q036.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31925, by decide⟩ ⟨31926, by decide⟩ ⟨31927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138954) = [(31925, 2), (31926, 2), (31927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum108 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum109 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum110 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum108 (mem159 Elkies28.K28Q036.datum108 hm0) ⟨31925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum109 (mem159 Elkies28.K28Q036.datum109 hm1) ⟨31926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum110 (mem159 Elkies28.K28Q036.datum110 hm2) ⟨31927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138954

namespace Row138955
local instance : Fact (Nat.Prime 375667) := ⟨Elkies28.K28Q036.datum112.prime⟩
noncomputable def split : SplitData 375667 where
  t0 := Elkies28.K28Q036.datum112.translatedRoot
  t1 := Elkies28.K28Q036.datum113.translatedRoot
  t2 := Elkies28.K28Q036.datum114.translatedRoot
  exponent := Elkies28.K28Q036.datum112.exponent
  root0 := Elkies28.K28Q036.datum112.root
  root1 := Elkies28.K28Q036.datum113.root
  root2 := Elkies28.K28Q036.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31929, by decide⟩ ⟨31930, by decide⟩ ⟨31931, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138955) = [(31929, 2), (31930, 2), (31931, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum112 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum113 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum114 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum112 (mem159 Elkies28.K28Q036.datum112 hm0) ⟨31929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum113 (mem159 Elkies28.K28Q036.datum113 hm1) ⟨31930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum114 (mem159 Elkies28.K28Q036.datum114 hm2) ⟨31931, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138955

namespace Row138956
local instance : Fact (Nat.Prime 375709) := ⟨Elkies28.K28Q036.datum117.prime⟩
noncomputable def split : SplitData 375709 where
  t0 := Elkies28.K28Q036.datum117.translatedRoot
  t1 := Elkies28.K28Q036.datum118.translatedRoot
  t2 := Elkies28.K28Q036.datum119.translatedRoot
  exponent := Elkies28.K28Q036.datum117.exponent
  root0 := Elkies28.K28Q036.datum117.root
  root1 := Elkies28.K28Q036.datum118.root
  root2 := Elkies28.K28Q036.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31934, by decide⟩ ⟨31935, by decide⟩ ⟨31936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138956) = [(31934, 2), (31935, 2), (31936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum117 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum118 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum119 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum117 (mem159 Elkies28.K28Q036.datum117 hm0) ⟨31934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum118 (mem159 Elkies28.K28Q036.datum118 hm1) ⟨31935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum119 (mem159 Elkies28.K28Q036.datum119 hm2) ⟨31936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138956

namespace Row138957
local instance : Fact (Nat.Prime 375773) := ⟨Elkies28.K28Q036.datum123.prime⟩
noncomputable def split : SplitData 375773 where
  t0 := Elkies28.K28Q036.datum123.translatedRoot
  t1 := Elkies28.K28Q036.datum124.translatedRoot
  t2 := Elkies28.K28Q036.datum125.translatedRoot
  exponent := Elkies28.K28Q036.datum123.exponent
  root0 := Elkies28.K28Q036.datum123.root
  root1 := Elkies28.K28Q036.datum124.root
  root2 := Elkies28.K28Q036.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31940, by decide⟩ ⟨31941, by decide⟩ ⟨31942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138957) = [(31940, 2), (31941, 2), (31942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum123 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum124 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum125 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum123 (mem159 Elkies28.K28Q036.datum123 hm0) ⟨31940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum124 (mem159 Elkies28.K28Q036.datum124 hm1) ⟨31941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum125 (mem159 Elkies28.K28Q036.datum125 hm2) ⟨31942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138957

namespace Row138958
local instance : Fact (Nat.Prime 375833) := ⟨Elkies28.K28Q036.datum129.prime⟩
noncomputable def split : SplitData 375833 where
  t0 := Elkies28.K28Q036.datum129.translatedRoot
  t1 := Elkies28.K28Q036.datum130.translatedRoot
  t2 := Elkies28.K28Q036.datum131.translatedRoot
  exponent := Elkies28.K28Q036.datum129.exponent
  root0 := Elkies28.K28Q036.datum129.root
  root1 := Elkies28.K28Q036.datum130.root
  root2 := Elkies28.K28Q036.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31946, by decide⟩ ⟨31947, by decide⟩ ⟨31948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138958) = [(31946, 2), (31947, 2), (31948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum129 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum130 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum131 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum129 (mem159 Elkies28.K28Q036.datum129 hm0) ⟨31946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum130 (mem159 Elkies28.K28Q036.datum130 hm1) ⟨31947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum131 (mem159 Elkies28.K28Q036.datum131 hm2) ⟨31948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138958

namespace Row138959
local instance : Fact (Nat.Prime 375923) := ⟨Elkies28.K28Q036.datum134.prime⟩
noncomputable def split : SplitData 375923 where
  t0 := Elkies28.K28Q036.datum134.translatedRoot
  t1 := Elkies28.K28Q036.datum135.translatedRoot
  t2 := Elkies28.K28Q036.datum136.translatedRoot
  exponent := Elkies28.K28Q036.datum134.exponent
  root0 := Elkies28.K28Q036.datum134.root
  root1 := Elkies28.K28Q036.datum135.root
  root2 := Elkies28.K28Q036.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31951, by decide⟩ ⟨31952, by decide⟩ ⟨31953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138959) = [(31951, 2), (31952, 2), (31953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum134 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum135 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum136 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum134 (mem159 Elkies28.K28Q036.datum134 hm0) ⟨31951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum135 (mem159 Elkies28.K28Q036.datum135 hm1) ⟨31952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum136 (mem159 Elkies28.K28Q036.datum136 hm2) ⟨31953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138959

namespace Row138960
local instance : Fact (Nat.Prime 376049) := ⟨Elkies28.K28Q036.datum142.prime⟩
noncomputable def split : SplitData 376049 where
  t0 := Elkies28.K28Q036.datum142.translatedRoot
  t1 := Elkies28.K28Q036.datum143.translatedRoot
  t2 := Elkies28.K28Q036.datum144.translatedRoot
  exponent := Elkies28.K28Q036.datum142.exponent
  root0 := Elkies28.K28Q036.datum142.root
  root1 := Elkies28.K28Q036.datum143.root
  root2 := Elkies28.K28Q036.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31959, by decide⟩ ⟨31960, by decide⟩ ⟨31961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138960) = [(31959, 2), (31960, 2), (31961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum142 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum143 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum144 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum142 (mem159 Elkies28.K28Q036.datum142 hm0) ⟨31959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum143 (mem159 Elkies28.K28Q036.datum143 hm1) ⟨31960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum144 (mem159 Elkies28.K28Q036.datum144 hm2) ⟨31961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138960

namespace Row138961
local instance : Fact (Nat.Prime 376171) := ⟨Elkies28.K28Q036.datum150.prime⟩
noncomputable def split : SplitData 376171 where
  t0 := Elkies28.K28Q036.datum150.translatedRoot
  t1 := Elkies28.K28Q036.datum151.translatedRoot
  t2 := Elkies28.K28Q036.datum152.translatedRoot
  exponent := Elkies28.K28Q036.datum150.exponent
  root0 := Elkies28.K28Q036.datum150.root
  root1 := Elkies28.K28Q036.datum151.root
  root2 := Elkies28.K28Q036.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31967, by decide⟩ ⟨31968, by decide⟩ ⟨31969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138961) = [(31967, 2), (31968, 2), (31969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum150 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum151 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum152 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum150 (mem159 Elkies28.K28Q036.datum150 hm0) ⟨31967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum151 (mem159 Elkies28.K28Q036.datum151 hm1) ⟨31968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum152 (mem159 Elkies28.K28Q036.datum152 hm2) ⟨31969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138961

namespace Row138962
local instance : Fact (Nat.Prime 376199) := ⟨Elkies28.K28Q036.datum154.prime⟩
noncomputable def split : SplitData 376199 where
  t0 := Elkies28.K28Q036.datum154.translatedRoot
  t1 := Elkies28.K28Q036.datum155.translatedRoot
  t2 := Elkies28.K28Q036.datum156.translatedRoot
  exponent := Elkies28.K28Q036.datum154.exponent
  root0 := Elkies28.K28Q036.datum154.root
  root1 := Elkies28.K28Q036.datum155.root
  root2 := Elkies28.K28Q036.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31971, by decide⟩ ⟨31972, by decide⟩ ⟨31973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138962) = [(31971, 2), (31972, 2), (31973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum154 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum155 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum156 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum154 (mem159 Elkies28.K28Q036.datum154 hm0) ⟨31971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum155 (mem159 Elkies28.K28Q036.datum155 hm1) ⟨31972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum156 (mem159 Elkies28.K28Q036.datum156 hm2) ⟨31973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138962

namespace Row138963
local instance : Fact (Nat.Prime 376291) := ⟨Elkies28.K28Q036.datum158.prime⟩
noncomputable def split : SplitData 376291 where
  t0 := Elkies28.K28Q036.datum158.translatedRoot
  t1 := Elkies28.K28Q036.datum159.translatedRoot
  t2 := Elkies28.K28Q036.datum160.translatedRoot
  exponent := Elkies28.K28Q036.datum158.exponent
  root0 := Elkies28.K28Q036.datum158.root
  root1 := Elkies28.K28Q036.datum159.root
  root2 := Elkies28.K28Q036.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31975, by decide⟩ ⟨31976, by decide⟩ ⟨31977, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138963) = [(31975, 2), (31976, 2), (31977, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum158 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum159 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum160 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum158 (mem159 Elkies28.K28Q036.datum158 hm0) ⟨31975, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum159 (mem159 Elkies28.K28Q036.datum159 hm1) ⟨31976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum160 (mem159 Elkies28.K28Q036.datum160 hm2) ⟨31977, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138963

namespace Row138964
local instance : Fact (Nat.Prime 376373) := ⟨Elkies28.K28Q036.datum163.prime⟩
noncomputable def split : SplitData 376373 where
  t0 := Elkies28.K28Q036.datum163.translatedRoot
  t1 := Elkies28.K28Q036.datum164.translatedRoot
  t2 := Elkies28.K28Q036.datum165.translatedRoot
  exponent := Elkies28.K28Q036.datum163.exponent
  root0 := Elkies28.K28Q036.datum163.root
  root1 := Elkies28.K28Q036.datum164.root
  root2 := Elkies28.K28Q036.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31980, by decide⟩ ⟨31981, by decide⟩ ⟨31982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138964) = [(31980, 2), (31981, 2), (31982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum163 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum164 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum165 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum163 (mem159 Elkies28.K28Q036.datum163 hm0) ⟨31980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum164 (mem159 Elkies28.K28Q036.datum164 hm1) ⟨31981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum165 (mem159 Elkies28.K28Q036.datum165 hm2) ⟨31982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138964

namespace Row138965
local instance : Fact (Nat.Prime 376463) := ⟨Elkies28.K28Q036.datum169.prime⟩
noncomputable def split : SplitData 376463 where
  t0 := Elkies28.K28Q036.datum169.translatedRoot
  t1 := Elkies28.K28Q036.datum170.translatedRoot
  t2 := Elkies28.K28Q036.datum171.translatedRoot
  exponent := Elkies28.K28Q036.datum169.exponent
  root0 := Elkies28.K28Q036.datum169.root
  root1 := Elkies28.K28Q036.datum170.root
  root2 := Elkies28.K28Q036.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31986, by decide⟩ ⟨31987, by decide⟩ ⟨31988, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138965) = [(31986, 2), (31987, 2), (31988, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum169 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum170 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum171 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum169 (mem159 Elkies28.K28Q036.datum169 hm0) ⟨31986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum170 (mem159 Elkies28.K28Q036.datum170 hm1) ⟨31987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum171 (mem159 Elkies28.K28Q036.datum171 hm2) ⟨31988, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138965

namespace Row138966
local instance : Fact (Nat.Prime 376529) := ⟨Elkies28.K28Q036.datum177.prime⟩
noncomputable def split : SplitData 376529 where
  t0 := Elkies28.K28Q036.datum177.translatedRoot
  t1 := Elkies28.K28Q036.datum178.translatedRoot
  t2 := Elkies28.K28Q036.datum179.translatedRoot
  exponent := Elkies28.K28Q036.datum177.exponent
  root0 := Elkies28.K28Q036.datum177.root
  root1 := Elkies28.K28Q036.datum178.root
  root2 := Elkies28.K28Q036.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31994, by decide⟩ ⟨31995, by decide⟩ ⟨31996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138966) = [(31994, 2), (31995, 2), (31996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum177 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum178 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum179 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum177 (mem159 Elkies28.K28Q036.datum177 hm0) ⟨31994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum178 (mem159 Elkies28.K28Q036.datum178 hm1) ⟨31995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum179 (mem159 Elkies28.K28Q036.datum179 hm2) ⟨31996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138966

namespace Row138967
local instance : Fact (Nat.Prime 376531) := ⟨Elkies28.K28Q036.datum180.prime⟩
noncomputable def split : SplitData 376531 where
  t0 := Elkies28.K28Q036.datum180.translatedRoot
  t1 := Elkies28.K28Q036.datum181.translatedRoot
  t2 := Elkies28.K28Q036.datum182.translatedRoot
  exponent := Elkies28.K28Q036.datum180.exponent
  root0 := Elkies28.K28Q036.datum180.root
  root1 := Elkies28.K28Q036.datum181.root
  root2 := Elkies28.K28Q036.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨31997, by decide⟩ ⟨31998, by decide⟩ ⟨31999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138967) = [(31997, 2), (31998, 2), (31999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum180 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum181 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum182 ∈ Elkies28.K28C159.rawData := by simp [Elkies28.K28C159.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum180 (mem159 Elkies28.K28Q036.datum180 hm0) ⟨31997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum181 (mem159 Elkies28.K28Q036.datum181 hm1) ⟨31998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum182 (mem159 Elkies28.K28Q036.datum182 hm2) ⟨31999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138967

namespace Row138968
local instance : Fact (Nat.Prime 376603) := ⟨Elkies28.K28Q036.datum187.prime⟩
noncomputable def split : SplitData 376603 where
  t0 := Elkies28.K28Q036.datum187.translatedRoot
  t1 := Elkies28.K28Q036.datum188.translatedRoot
  t2 := Elkies28.K28Q036.datum189.translatedRoot
  exponent := Elkies28.K28Q036.datum187.exponent
  root0 := Elkies28.K28Q036.datum187.root
  root1 := Elkies28.K28Q036.datum188.root
  root2 := Elkies28.K28Q036.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32004, by decide⟩ ⟨32005, by decide⟩ ⟨32006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138968) = [(32004, 2), (32005, 2), (32006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum187 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum188 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum189 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum187 (mem160 Elkies28.K28Q036.datum187 hm0) ⟨32004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum188 (mem160 Elkies28.K28Q036.datum188 hm1) ⟨32005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum189 (mem160 Elkies28.K28Q036.datum189 hm2) ⟨32006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138968

namespace Row138969
local instance : Fact (Nat.Prime 376793) := ⟨Elkies28.K28Q036.datum198.prime⟩
noncomputable def split : SplitData 376793 where
  t0 := Elkies28.K28Q036.datum198.translatedRoot
  t1 := Elkies28.K28Q036.datum199.translatedRoot
  t2 := Elkies28.K28Q036.datum200.translatedRoot
  exponent := Elkies28.K28Q036.datum198.exponent
  root0 := Elkies28.K28Q036.datum198.root
  root1 := Elkies28.K28Q036.datum199.root
  root2 := Elkies28.K28Q036.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32015, by decide⟩ ⟨32016, by decide⟩ ⟨32017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138969) = [(32015, 2), (32016, 2), (32017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum198 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum199 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum200 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum198 (mem160 Elkies28.K28Q036.datum198 hm0) ⟨32015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum199 (mem160 Elkies28.K28Q036.datum199 hm1) ⟨32016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum200 (mem160 Elkies28.K28Q036.datum200 hm2) ⟨32017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138969

namespace Row138970
local instance : Fact (Nat.Prime 376933) := ⟨Elkies28.K28Q036.datum210.prime⟩
noncomputable def split : SplitData 376933 where
  t0 := Elkies28.K28Q036.datum210.translatedRoot
  t1 := Elkies28.K28Q036.datum211.translatedRoot
  t2 := Elkies28.K28Q036.datum212.translatedRoot
  exponent := Elkies28.K28Q036.datum210.exponent
  root0 := Elkies28.K28Q036.datum210.root
  root1 := Elkies28.K28Q036.datum211.root
  root2 := Elkies28.K28Q036.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32027, by decide⟩ ⟨32028, by decide⟩ ⟨32029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138970) = [(32027, 2), (32028, 2), (32029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum210 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum211 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum212 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum210 (mem160 Elkies28.K28Q036.datum210 hm0) ⟨32027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum211 (mem160 Elkies28.K28Q036.datum211 hm1) ⟨32028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum212 (mem160 Elkies28.K28Q036.datum212 hm2) ⟨32029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138970

namespace Row138971
local instance : Fact (Nat.Prime 377051) := ⟨Elkies28.K28Q036.datum215.prime⟩
noncomputable def split : SplitData 377051 where
  t0 := Elkies28.K28Q036.datum215.translatedRoot
  t1 := Elkies28.K28Q036.datum216.translatedRoot
  t2 := Elkies28.K28Q036.datum217.translatedRoot
  exponent := Elkies28.K28Q036.datum215.exponent
  root0 := Elkies28.K28Q036.datum215.root
  root1 := Elkies28.K28Q036.datum216.root
  root2 := Elkies28.K28Q036.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32032, by decide⟩ ⟨32033, by decide⟩ ⟨32034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138971) = [(32032, 2), (32033, 2), (32034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum215 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum216 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum217 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum215 (mem160 Elkies28.K28Q036.datum215 hm0) ⟨32032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum216 (mem160 Elkies28.K28Q036.datum216 hm1) ⟨32033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum217 (mem160 Elkies28.K28Q036.datum217 hm2) ⟨32034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138971

namespace Row138972
local instance : Fact (Nat.Prime 377219) := ⟨Elkies28.K28Q036.datum221.prime⟩
noncomputable def split : SplitData 377219 where
  t0 := Elkies28.K28Q036.datum221.translatedRoot
  t1 := Elkies28.K28Q036.datum222.translatedRoot
  t2 := Elkies28.K28Q036.datum223.translatedRoot
  exponent := Elkies28.K28Q036.datum221.exponent
  root0 := Elkies28.K28Q036.datum221.root
  root1 := Elkies28.K28Q036.datum222.root
  root2 := Elkies28.K28Q036.datum223.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32038, by decide⟩ ⟨32039, by decide⟩ ⟨32040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138972) = [(32038, 2), (32039, 2), (32040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum221 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum222 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum223 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum221 (mem160 Elkies28.K28Q036.datum221 hm0) ⟨32038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum222 (mem160 Elkies28.K28Q036.datum222 hm1) ⟨32039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum223 (mem160 Elkies28.K28Q036.datum223 hm2) ⟨32040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138972

namespace Row138973
local instance : Fact (Nat.Prime 377327) := ⟨Elkies28.K28Q036.datum229.prime⟩
noncomputable def split : SplitData 377327 where
  t0 := Elkies28.K28Q036.datum229.translatedRoot
  t1 := Elkies28.K28Q036.datum230.translatedRoot
  t2 := Elkies28.K28Q036.datum231.translatedRoot
  exponent := Elkies28.K28Q036.datum229.exponent
  root0 := Elkies28.K28Q036.datum229.root
  root1 := Elkies28.K28Q036.datum230.root
  root2 := Elkies28.K28Q036.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32046, by decide⟩ ⟨32047, by decide⟩ ⟨32048, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138973) = [(32046, 2), (32047, 2), (32048, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum229 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum230 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum231 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum229 (mem160 Elkies28.K28Q036.datum229 hm0) ⟨32046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum230 (mem160 Elkies28.K28Q036.datum230 hm1) ⟨32047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum231 (mem160 Elkies28.K28Q036.datum231 hm2) ⟨32048, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138973

namespace Row138974
local instance : Fact (Nat.Prime 377339) := ⟨Elkies28.K28Q036.datum232.prime⟩
noncomputable def split : SplitData 377339 where
  t0 := Elkies28.K28Q036.datum232.translatedRoot
  t1 := Elkies28.K28Q036.datum233.translatedRoot
  t2 := Elkies28.K28Q036.datum234.translatedRoot
  exponent := Elkies28.K28Q036.datum232.exponent
  root0 := Elkies28.K28Q036.datum232.root
  root1 := Elkies28.K28Q036.datum233.root
  root2 := Elkies28.K28Q036.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32049, by decide⟩ ⟨32050, by decide⟩ ⟨32051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138974) = [(32049, 2), (32050, 2), (32051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum232 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum233 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum234 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum232 (mem160 Elkies28.K28Q036.datum232 hm0) ⟨32049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum233 (mem160 Elkies28.K28Q036.datum233 hm1) ⟨32050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum234 (mem160 Elkies28.K28Q036.datum234 hm2) ⟨32051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138974

namespace Row138975
local instance : Fact (Nat.Prime 377353) := ⟨Elkies28.K28Q036.datum236.prime⟩
noncomputable def split : SplitData 377353 where
  t0 := Elkies28.K28Q036.datum236.translatedRoot
  t1 := Elkies28.K28Q036.datum237.translatedRoot
  t2 := Elkies28.K28Q036.datum238.translatedRoot
  exponent := Elkies28.K28Q036.datum236.exponent
  root0 := Elkies28.K28Q036.datum236.root
  root1 := Elkies28.K28Q036.datum237.root
  root2 := Elkies28.K28Q036.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32053, by decide⟩ ⟨32054, by decide⟩ ⟨32055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138975) = [(32053, 2), (32054, 2), (32055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum236 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum237 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum238 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum236 (mem160 Elkies28.K28Q036.datum236 hm0) ⟨32053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum237 (mem160 Elkies28.K28Q036.datum237 hm1) ⟨32054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum238 (mem160 Elkies28.K28Q036.datum238 hm2) ⟨32055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138975

namespace Row138976
local instance : Fact (Nat.Prime 377387) := ⟨Elkies28.K28Q036.datum240.prime⟩
noncomputable def split : SplitData 377387 where
  t0 := Elkies28.K28Q036.datum240.translatedRoot
  t1 := Elkies28.K28Q036.datum241.translatedRoot
  t2 := Elkies28.K28Q036.datum242.translatedRoot
  exponent := Elkies28.K28Q036.datum240.exponent
  root0 := Elkies28.K28Q036.datum240.root
  root1 := Elkies28.K28Q036.datum241.root
  root2 := Elkies28.K28Q036.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32057, by decide⟩ ⟨32058, by decide⟩ ⟨32059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138976) = [(32057, 2), (32058, 2), (32059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum240 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum241 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum242 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum240 (mem160 Elkies28.K28Q036.datum240 hm0) ⟨32057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum241 (mem160 Elkies28.K28Q036.datum241 hm1) ⟨32058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum242 (mem160 Elkies28.K28Q036.datum242 hm2) ⟨32059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138976

namespace Row138977
local instance : Fact (Nat.Prime 377681) := ⟨Elkies28.K28Q036.datum252.prime⟩
noncomputable def split : SplitData 377681 where
  t0 := Elkies28.K28Q036.datum252.translatedRoot
  t1 := Elkies28.K28Q036.datum253.translatedRoot
  t2 := Elkies28.K28Q036.datum254.translatedRoot
  exponent := Elkies28.K28Q036.datum252.exponent
  root0 := Elkies28.K28Q036.datum252.root
  root1 := Elkies28.K28Q036.datum253.root
  root2 := Elkies28.K28Q036.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32069, by decide⟩ ⟨32070, by decide⟩ ⟨32071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138977) = [(32069, 2), (32070, 2), (32071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum252 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum253 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum254 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum252 (mem160 Elkies28.K28Q036.datum252 hm0) ⟨32069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum253 (mem160 Elkies28.K28Q036.datum253 hm1) ⟨32070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum254 (mem160 Elkies28.K28Q036.datum254 hm2) ⟨32071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138977

namespace Row138978
local instance : Fact (Nat.Prime 377717) := ⟨Elkies28.K28Q036.datum256.prime⟩
noncomputable def split : SplitData 377717 where
  t0 := Elkies28.K28Q036.datum256.translatedRoot
  t1 := Elkies28.K28Q036.datum257.translatedRoot
  t2 := Elkies28.K28Q036.datum258.translatedRoot
  exponent := Elkies28.K28Q036.datum256.exponent
  root0 := Elkies28.K28Q036.datum256.root
  root1 := Elkies28.K28Q036.datum257.root
  root2 := Elkies28.K28Q036.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32073, by decide⟩ ⟨32074, by decide⟩ ⟨32075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138978) = [(32073, 2), (32074, 2), (32075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum256 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum257 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum258 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum256 (mem160 Elkies28.K28Q036.datum256 hm0) ⟨32073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum257 (mem160 Elkies28.K28Q036.datum257 hm1) ⟨32074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum258 (mem160 Elkies28.K28Q036.datum258 hm2) ⟨32075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138978

namespace Row138979
local instance : Fact (Nat.Prime 377749) := ⟨Elkies28.K28Q036.datum259.prime⟩
noncomputable def split : SplitData 377749 where
  t0 := Elkies28.K28Q036.datum259.translatedRoot
  t1 := Elkies28.K28Q036.datum260.translatedRoot
  t2 := Elkies28.K28Q036.datum261.translatedRoot
  exponent := Elkies28.K28Q036.datum259.exponent
  root0 := Elkies28.K28Q036.datum259.root
  root1 := Elkies28.K28Q036.datum260.root
  root2 := Elkies28.K28Q036.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32076, by decide⟩ ⟨32077, by decide⟩ ⟨32078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138979) = [(32076, 2), (32077, 2), (32078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum259 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum260 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum261 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum259 (mem160 Elkies28.K28Q036.datum259 hm0) ⟨32076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum260 (mem160 Elkies28.K28Q036.datum260 hm1) ⟨32077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum261 (mem160 Elkies28.K28Q036.datum261 hm2) ⟨32078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138979

namespace Row138980
local instance : Fact (Nat.Prime 377873) := ⟨Elkies28.K28Q036.datum266.prime⟩
noncomputable def split : SplitData 377873 where
  t0 := Elkies28.K28Q036.datum266.translatedRoot
  t1 := Elkies28.K28Q036.datum267.translatedRoot
  t2 := Elkies28.K28Q036.datum268.translatedRoot
  exponent := Elkies28.K28Q036.datum266.exponent
  root0 := Elkies28.K28Q036.datum266.root
  root1 := Elkies28.K28Q036.datum267.root
  root2 := Elkies28.K28Q036.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32083, by decide⟩ ⟨32084, by decide⟩ ⟨32085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138980) = [(32083, 2), (32084, 2), (32085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum266 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum267 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum268 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum266 (mem160 Elkies28.K28Q036.datum266 hm0) ⟨32083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum267 (mem160 Elkies28.K28Q036.datum267 hm1) ⟨32084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum268 (mem160 Elkies28.K28Q036.datum268 hm2) ⟨32085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138980

namespace Row138981
local instance : Fact (Nat.Prime 377887) := ⟨Elkies28.K28Q036.datum269.prime⟩
noncomputable def split : SplitData 377887 where
  t0 := Elkies28.K28Q036.datum269.translatedRoot
  t1 := Elkies28.K28Q036.datum270.translatedRoot
  t2 := Elkies28.K28Q036.datum271.translatedRoot
  exponent := Elkies28.K28Q036.datum269.exponent
  root0 := Elkies28.K28Q036.datum269.root
  root1 := Elkies28.K28Q036.datum270.root
  root2 := Elkies28.K28Q036.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32086, by decide⟩ ⟨32087, by decide⟩ ⟨32088, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138981) = [(32086, 2), (32087, 2), (32088, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum269 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum270 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum271 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum269 (mem160 Elkies28.K28Q036.datum269 hm0) ⟨32086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum270 (mem160 Elkies28.K28Q036.datum270 hm1) ⟨32087, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum271 (mem160 Elkies28.K28Q036.datum271 hm2) ⟨32088, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138981

namespace Row138982
local instance : Fact (Nat.Prime 377911) := ⟨Elkies28.K28Q036.datum272.prime⟩
noncomputable def split : SplitData 377911 where
  t0 := Elkies28.K28Q036.datum272.translatedRoot
  t1 := Elkies28.K28Q036.datum273.translatedRoot
  t2 := Elkies28.K28Q036.datum274.translatedRoot
  exponent := Elkies28.K28Q036.datum272.exponent
  root0 := Elkies28.K28Q036.datum272.root
  root1 := Elkies28.K28Q036.datum273.root
  root2 := Elkies28.K28Q036.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32089, by decide⟩ ⟨32090, by decide⟩ ⟨32091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138982) = [(32089, 2), (32090, 2), (32091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum272 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum273 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum274 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum272 (mem160 Elkies28.K28Q036.datum272 hm0) ⟨32089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum273 (mem160 Elkies28.K28Q036.datum273 hm1) ⟨32090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum274 (mem160 Elkies28.K28Q036.datum274 hm2) ⟨32091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138982

namespace Row138983
local instance : Fact (Nat.Prime 378083) := ⟨Elkies28.K28Q036.datum281.prime⟩
noncomputable def split : SplitData 378083 where
  t0 := Elkies28.K28Q036.datum281.translatedRoot
  t1 := Elkies28.K28Q036.datum282.translatedRoot
  t2 := Elkies28.K28Q036.datum283.translatedRoot
  exponent := Elkies28.K28Q036.datum281.exponent
  root0 := Elkies28.K28Q036.datum281.root
  root1 := Elkies28.K28Q036.datum282.root
  root2 := Elkies28.K28Q036.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32098, by decide⟩ ⟨32099, by decide⟩ ⟨32100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138983) = [(32098, 2), (32099, 2), (32100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum281 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum282 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum283 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum281 (mem160 Elkies28.K28Q036.datum281 hm0) ⟨32098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum282 (mem160 Elkies28.K28Q036.datum282 hm1) ⟨32099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum283 (mem160 Elkies28.K28Q036.datum283 hm2) ⟨32100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138983

namespace Row138984
local instance : Fact (Nat.Prime 378101) := ⟨Elkies28.K28Q036.datum284.prime⟩
noncomputable def split : SplitData 378101 where
  t0 := Elkies28.K28Q036.datum284.translatedRoot
  t1 := Elkies28.K28Q036.datum285.translatedRoot
  t2 := Elkies28.K28Q036.datum286.translatedRoot
  exponent := Elkies28.K28Q036.datum284.exponent
  root0 := Elkies28.K28Q036.datum284.root
  root1 := Elkies28.K28Q036.datum285.root
  root2 := Elkies28.K28Q036.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32101, by decide⟩ ⟨32102, by decide⟩ ⟨32103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138984) = [(32101, 2), (32102, 2), (32103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum284 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum285 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum286 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum284 (mem160 Elkies28.K28Q036.datum284 hm0) ⟨32101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum285 (mem160 Elkies28.K28Q036.datum285 hm1) ⟨32102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum286 (mem160 Elkies28.K28Q036.datum286 hm2) ⟨32103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138984

namespace Row138985
local instance : Fact (Nat.Prime 378127) := ⟨Elkies28.K28Q036.datum287.prime⟩
noncomputable def split : SplitData 378127 where
  t0 := Elkies28.K28Q036.datum287.translatedRoot
  t1 := Elkies28.K28Q036.datum288.translatedRoot
  t2 := Elkies28.K28Q036.datum289.translatedRoot
  exponent := Elkies28.K28Q036.datum287.exponent
  root0 := Elkies28.K28Q036.datum287.root
  root1 := Elkies28.K28Q036.datum288.root
  root2 := Elkies28.K28Q036.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32104, by decide⟩ ⟨32105, by decide⟩ ⟨32106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138985) = [(32104, 2), (32105, 2), (32106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum287 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum288 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum289 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum287 (mem160 Elkies28.K28Q036.datum287 hm0) ⟨32104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum288 (mem160 Elkies28.K28Q036.datum288 hm1) ⟨32105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum289 (mem160 Elkies28.K28Q036.datum289 hm2) ⟨32106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138985

namespace Row138986
local instance : Fact (Nat.Prime 378229) := ⟨Elkies28.K28Q036.datum294.prime⟩
noncomputable def split : SplitData 378229 where
  t0 := Elkies28.K28Q036.datum294.translatedRoot
  t1 := Elkies28.K28Q036.datum295.translatedRoot
  t2 := Elkies28.K28Q036.datum296.translatedRoot
  exponent := Elkies28.K28Q036.datum294.exponent
  root0 := Elkies28.K28Q036.datum294.root
  root1 := Elkies28.K28Q036.datum295.root
  root2 := Elkies28.K28Q036.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32111, by decide⟩ ⟨32112, by decide⟩ ⟨32113, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138986) = [(32111, 2), (32112, 2), (32113, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum294 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum295 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum296 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum294 (mem160 Elkies28.K28Q036.datum294 hm0) ⟨32111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum295 (mem160 Elkies28.K28Q036.datum295 hm1) ⟨32112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum296 (mem160 Elkies28.K28Q036.datum296 hm2) ⟨32113, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138986

namespace Row138987
local instance : Fact (Nat.Prime 378289) := ⟨Elkies28.K28Q036.datum301.prime⟩
noncomputable def split : SplitData 378289 where
  t0 := Elkies28.K28Q036.datum301.translatedRoot
  t1 := Elkies28.K28Q036.datum302.translatedRoot
  t2 := Elkies28.K28Q036.datum303.translatedRoot
  exponent := Elkies28.K28Q036.datum301.exponent
  root0 := Elkies28.K28Q036.datum301.root
  root1 := Elkies28.K28Q036.datum302.root
  root2 := Elkies28.K28Q036.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32118, by decide⟩ ⟨32119, by decide⟩ ⟨32120, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138987) = [(32118, 2), (32119, 2), (32120, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum301 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum302 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum303 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum301 (mem160 Elkies28.K28Q036.datum301 hm0) ⟨32118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum302 (mem160 Elkies28.K28Q036.datum302 hm1) ⟨32119, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum303 (mem160 Elkies28.K28Q036.datum303 hm2) ⟨32120, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138987

namespace Row138988
local instance : Fact (Nat.Prime 378407) := ⟨Elkies28.K28Q036.datum306.prime⟩
noncomputable def split : SplitData 378407 where
  t0 := Elkies28.K28Q036.datum306.translatedRoot
  t1 := Elkies28.K28Q036.datum307.translatedRoot
  t2 := Elkies28.K28Q036.datum308.translatedRoot
  exponent := Elkies28.K28Q036.datum306.exponent
  root0 := Elkies28.K28Q036.datum306.root
  root1 := Elkies28.K28Q036.datum307.root
  root2 := Elkies28.K28Q036.datum308.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32123, by decide⟩ ⟨32124, by decide⟩ ⟨32125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138988) = [(32123, 2), (32124, 2), (32125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum306 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum307 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum308 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum306 (mem160 Elkies28.K28Q036.datum306 hm0) ⟨32123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum307 (mem160 Elkies28.K28Q036.datum307 hm1) ⟨32124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum308 (mem160 Elkies28.K28Q036.datum308 hm2) ⟨32125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138988

namespace Row138989
local instance : Fact (Nat.Prime 378509) := ⟨Elkies28.K28Q036.datum312.prime⟩
noncomputable def split : SplitData 378509 where
  t0 := Elkies28.K28Q036.datum312.translatedRoot
  t1 := Elkies28.K28Q036.datum313.translatedRoot
  t2 := Elkies28.K28Q036.datum314.translatedRoot
  exponent := Elkies28.K28Q036.datum312.exponent
  root0 := Elkies28.K28Q036.datum312.root
  root1 := Elkies28.K28Q036.datum313.root
  root2 := Elkies28.K28Q036.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32129, by decide⟩ ⟨32130, by decide⟩ ⟨32131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138989) = [(32129, 2), (32130, 2), (32131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum312 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum313 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum314 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum312 (mem160 Elkies28.K28Q036.datum312 hm0) ⟨32129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum313 (mem160 Elkies28.K28Q036.datum313 hm1) ⟨32130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum314 (mem160 Elkies28.K28Q036.datum314 hm2) ⟨32131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138989

namespace Row138990
local instance : Fact (Nat.Prime 378629) := ⟨Elkies28.K28Q036.datum320.prime⟩
noncomputable def split : SplitData 378629 where
  t0 := Elkies28.K28Q036.datum320.translatedRoot
  t1 := Elkies28.K28Q036.datum321.translatedRoot
  t2 := Elkies28.K28Q036.datum322.translatedRoot
  exponent := Elkies28.K28Q036.datum320.exponent
  root0 := Elkies28.K28Q036.datum320.root
  root1 := Elkies28.K28Q036.datum321.root
  root2 := Elkies28.K28Q036.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32137, by decide⟩ ⟨32138, by decide⟩ ⟨32139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138990) = [(32137, 2), (32138, 2), (32139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum320 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum321 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum322 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum320 (mem160 Elkies28.K28Q036.datum320 hm0) ⟨32137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum321 (mem160 Elkies28.K28Q036.datum321 hm1) ⟨32138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum322 (mem160 Elkies28.K28Q036.datum322 hm2) ⟨32139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138990

namespace Row138991
local instance : Fact (Nat.Prime 378713) := ⟨Elkies28.K28Q036.datum325.prime⟩
noncomputable def split : SplitData 378713 where
  t0 := Elkies28.K28Q036.datum325.translatedRoot
  t1 := Elkies28.K28Q036.datum326.translatedRoot
  t2 := Elkies28.K28Q036.datum327.translatedRoot
  exponent := Elkies28.K28Q036.datum325.exponent
  root0 := Elkies28.K28Q036.datum325.root
  root1 := Elkies28.K28Q036.datum326.root
  root2 := Elkies28.K28Q036.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32142, by decide⟩ ⟨32143, by decide⟩ ⟨32144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138991) = [(32142, 2), (32143, 2), (32144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum325 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum326 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum327 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum325 (mem160 Elkies28.K28Q036.datum325 hm0) ⟨32142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum326 (mem160 Elkies28.K28Q036.datum326 hm1) ⟨32143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum327 (mem160 Elkies28.K28Q036.datum327 hm2) ⟨32144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138991

namespace Row138992
local instance : Fact (Nat.Prime 378757) := ⟨Elkies28.K28Q036.datum328.prime⟩
noncomputable def split : SplitData 378757 where
  t0 := Elkies28.K28Q036.datum328.translatedRoot
  t1 := Elkies28.K28Q036.datum329.translatedRoot
  t2 := Elkies28.K28Q036.datum330.translatedRoot
  exponent := Elkies28.K28Q036.datum328.exponent
  root0 := Elkies28.K28Q036.datum328.root
  root1 := Elkies28.K28Q036.datum329.root
  root2 := Elkies28.K28Q036.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32145, by decide⟩ ⟨32146, by decide⟩ ⟨32147, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138992) = [(32145, 2), (32146, 2), (32147, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum328 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum329 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum330 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum328 (mem160 Elkies28.K28Q036.datum328 hm0) ⟨32145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum329 (mem160 Elkies28.K28Q036.datum329 hm1) ⟨32146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum330 (mem160 Elkies28.K28Q036.datum330 hm2) ⟨32147, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138992

namespace Row138993
local instance : Fact (Nat.Prime 378761) := ⟨Elkies28.K28Q036.datum331.prime⟩
noncomputable def split : SplitData 378761 where
  t0 := Elkies28.K28Q036.datum331.translatedRoot
  t1 := Elkies28.K28Q036.datum332.translatedRoot
  t2 := Elkies28.K28Q036.datum333.translatedRoot
  exponent := Elkies28.K28Q036.datum331.exponent
  root0 := Elkies28.K28Q036.datum331.root
  root1 := Elkies28.K28Q036.datum332.root
  root2 := Elkies28.K28Q036.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32148, by decide⟩ ⟨32149, by decide⟩ ⟨32150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138993) = [(32148, 2), (32149, 2), (32150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum331 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum332 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum333 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum331 (mem160 Elkies28.K28Q036.datum331 hm0) ⟨32148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum332 (mem160 Elkies28.K28Q036.datum332 hm1) ⟨32149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum333 (mem160 Elkies28.K28Q036.datum333 hm2) ⟨32150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138993

namespace Row138994
local instance : Fact (Nat.Prime 378793) := ⟨Elkies28.K28Q036.datum334.prime⟩
noncomputable def split : SplitData 378793 where
  t0 := Elkies28.K28Q036.datum334.translatedRoot
  t1 := Elkies28.K28Q036.datum335.translatedRoot
  t2 := Elkies28.K28Q036.datum336.translatedRoot
  exponent := Elkies28.K28Q036.datum334.exponent
  root0 := Elkies28.K28Q036.datum334.root
  root1 := Elkies28.K28Q036.datum335.root
  root2 := Elkies28.K28Q036.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32151, by decide⟩ ⟨32152, by decide⟩ ⟨32153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138994) = [(32151, 2), (32152, 2), (32153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum334 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum335 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum336 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum334 (mem160 Elkies28.K28Q036.datum334 hm0) ⟨32151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum335 (mem160 Elkies28.K28Q036.datum335 hm1) ⟨32152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum336 (mem160 Elkies28.K28Q036.datum336 hm2) ⟨32153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138994

namespace Row138995
local instance : Fact (Nat.Prime 378977) := ⟨Elkies28.K28Q036.datum343.prime⟩
noncomputable def split : SplitData 378977 where
  t0 := Elkies28.K28Q036.datum343.translatedRoot
  t1 := Elkies28.K28Q036.datum344.translatedRoot
  t2 := Elkies28.K28Q036.datum345.translatedRoot
  exponent := Elkies28.K28Q036.datum343.exponent
  root0 := Elkies28.K28Q036.datum343.root
  root1 := Elkies28.K28Q036.datum344.root
  root2 := Elkies28.K28Q036.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32160, by decide⟩ ⟨32161, by decide⟩ ⟨32162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138995) = [(32160, 2), (32161, 2), (32162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum343 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum344 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum345 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum343 (mem160 Elkies28.K28Q036.datum343 hm0) ⟨32160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum344 (mem160 Elkies28.K28Q036.datum344 hm1) ⟨32161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum345 (mem160 Elkies28.K28Q036.datum345 hm2) ⟨32162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138995

namespace Row138996
local instance : Fact (Nat.Prime 378997) := ⟨Elkies28.K28Q036.datum346.prime⟩
noncomputable def split : SplitData 378997 where
  t0 := Elkies28.K28Q036.datum346.translatedRoot
  t1 := Elkies28.K28Q036.datum347.translatedRoot
  t2 := Elkies28.K28Q036.datum348.translatedRoot
  exponent := Elkies28.K28Q036.datum346.exponent
  root0 := Elkies28.K28Q036.datum346.root
  root1 := Elkies28.K28Q036.datum347.root
  root2 := Elkies28.K28Q036.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32163, by decide⟩ ⟨32164, by decide⟩ ⟨32165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138996) = [(32163, 2), (32164, 2), (32165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum346 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum347 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum348 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum346 (mem160 Elkies28.K28Q036.datum346 hm0) ⟨32163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum347 (mem160 Elkies28.K28Q036.datum347 hm1) ⟨32164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum348 (mem160 Elkies28.K28Q036.datum348 hm2) ⟨32165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138996

namespace Row138997
local instance : Fact (Nat.Prime 379033) := ⟨Elkies28.K28Q036.datum352.prime⟩
noncomputable def split : SplitData 379033 where
  t0 := Elkies28.K28Q036.datum352.translatedRoot
  t1 := Elkies28.K28Q036.datum353.translatedRoot
  t2 := Elkies28.K28Q036.datum354.translatedRoot
  exponent := Elkies28.K28Q036.datum352.exponent
  root0 := Elkies28.K28Q036.datum352.root
  root1 := Elkies28.K28Q036.datum353.root
  root2 := Elkies28.K28Q036.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32169, by decide⟩ ⟨32170, by decide⟩ ⟨32171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138997) = [(32169, 2), (32170, 2), (32171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum352 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum353 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum354 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum352 (mem160 Elkies28.K28Q036.datum352 hm0) ⟨32169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum353 (mem160 Elkies28.K28Q036.datum353 hm1) ⟨32170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum354 (mem160 Elkies28.K28Q036.datum354 hm2) ⟨32171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138997

namespace Row138998
local instance : Fact (Nat.Prime 379073) := ⟨Elkies28.K28Q036.datum356.prime⟩
noncomputable def split : SplitData 379073 where
  t0 := Elkies28.K28Q036.datum356.translatedRoot
  t1 := Elkies28.K28Q036.datum357.translatedRoot
  t2 := Elkies28.K28Q036.datum358.translatedRoot
  exponent := Elkies28.K28Q036.datum356.exponent
  root0 := Elkies28.K28Q036.datum356.root
  root1 := Elkies28.K28Q036.datum357.root
  root2 := Elkies28.K28Q036.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32173, by decide⟩ ⟨32174, by decide⟩ ⟨32175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138998) = [(32173, 2), (32174, 2), (32175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum356 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum357 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum358 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum356 (mem160 Elkies28.K28Q036.datum356 hm0) ⟨32173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum357 (mem160 Elkies28.K28Q036.datum357 hm1) ⟨32174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum358 (mem160 Elkies28.K28Q036.datum358 hm2) ⟨32175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138998

namespace Row138999
local instance : Fact (Nat.Prime 379123) := ⟨Elkies28.K28Q036.datum362.prime⟩
noncomputable def split : SplitData 379123 where
  t0 := Elkies28.K28Q036.datum362.translatedRoot
  t1 := Elkies28.K28Q036.datum363.translatedRoot
  t2 := Elkies28.K28Q036.datum364.translatedRoot
  exponent := Elkies28.K28Q036.datum362.exponent
  root0 := Elkies28.K28Q036.datum362.root
  root1 := Elkies28.K28Q036.datum363.root
  root2 := Elkies28.K28Q036.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32179, by decide⟩ ⟨32180, by decide⟩ ⟨32181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138999) = [(32179, 2), (32180, 2), (32181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum362 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum363 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum364 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum362 (mem160 Elkies28.K28Q036.datum362 hm0) ⟨32179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum363 (mem160 Elkies28.K28Q036.datum363 hm1) ⟨32180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum364 (mem160 Elkies28.K28Q036.datum364 hm2) ⟨32181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138999

namespace Row139000
local instance : Fact (Nat.Prime 379147) := ⟨Elkies28.K28Q036.datum365.prime⟩
noncomputable def split : SplitData 379147 where
  t0 := Elkies28.K28Q036.datum365.translatedRoot
  t1 := Elkies28.K28Q036.datum366.translatedRoot
  t2 := Elkies28.K28Q036.datum367.translatedRoot
  exponent := Elkies28.K28Q036.datum365.exponent
  root0 := Elkies28.K28Q036.datum365.root
  root1 := Elkies28.K28Q036.datum366.root
  root2 := Elkies28.K28Q036.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32182, by decide⟩ ⟨32183, by decide⟩ ⟨32184, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139000) = [(32182, 2), (32183, 2), (32184, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum365 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum366 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum367 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum365 (mem160 Elkies28.K28Q036.datum365 hm0) ⟨32182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum366 (mem160 Elkies28.K28Q036.datum366 hm1) ⟨32183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum367 (mem160 Elkies28.K28Q036.datum367 hm2) ⟨32184, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139000

namespace Row139001
local instance : Fact (Nat.Prime 379207) := ⟨Elkies28.K28Q036.datum372.prime⟩
noncomputable def split : SplitData 379207 where
  t0 := Elkies28.K28Q036.datum372.translatedRoot
  t1 := Elkies28.K28Q036.datum373.translatedRoot
  t2 := Elkies28.K28Q036.datum374.translatedRoot
  exponent := Elkies28.K28Q036.datum372.exponent
  root0 := Elkies28.K28Q036.datum372.root
  root1 := Elkies28.K28Q036.datum373.root
  root2 := Elkies28.K28Q036.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32189, by decide⟩ ⟨32190, by decide⟩ ⟨32191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139001) = [(32189, 2), (32190, 2), (32191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum372 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum373 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum374 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum372 (mem160 Elkies28.K28Q036.datum372 hm0) ⟨32189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum373 (mem160 Elkies28.K28Q036.datum373 hm1) ⟨32190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum374 (mem160 Elkies28.K28Q036.datum374 hm2) ⟨32191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139001

namespace Row139002
local instance : Fact (Nat.Prime 379343) := ⟨Elkies28.K28Q036.datum376.prime⟩
noncomputable def split : SplitData 379343 where
  t0 := Elkies28.K28Q036.datum376.translatedRoot
  t1 := Elkies28.K28Q036.datum377.translatedRoot
  t2 := Elkies28.K28Q036.datum378.translatedRoot
  exponent := Elkies28.K28Q036.datum376.exponent
  root0 := Elkies28.K28Q036.datum376.root
  root1 := Elkies28.K28Q036.datum377.root
  root2 := Elkies28.K28Q036.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32193, by decide⟩ ⟨32194, by decide⟩ ⟨32195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139002) = [(32193, 2), (32194, 2), (32195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum376 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum377 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum378 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum376 (mem160 Elkies28.K28Q036.datum376 hm0) ⟨32193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum377 (mem160 Elkies28.K28Q036.datum377 hm1) ⟨32194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum378 (mem160 Elkies28.K28Q036.datum378 hm2) ⟨32195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139002

namespace Row139003
local instance : Fact (Nat.Prime 379441) := ⟨Elkies28.K28Q036.datum382.prime⟩
noncomputable def split : SplitData 379441 where
  t0 := Elkies28.K28Q036.datum382.translatedRoot
  t1 := Elkies28.K28Q036.datum383.translatedRoot
  t2 := Elkies28.K28Q036.datum384.translatedRoot
  exponent := Elkies28.K28Q036.datum382.exponent
  root0 := Elkies28.K28Q036.datum382.root
  root1 := Elkies28.K28Q036.datum383.root
  root2 := Elkies28.K28Q036.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32199, by decide⟩ ⟨32200, by decide⟩ ⟨32201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139003) = [(32199, 2), (32200, 2), (32201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum382 ∈ Elkies28.K28C160.rawData := by simp [Elkies28.K28C160.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum383 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum384 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum382 (mem160 Elkies28.K28Q036.datum382 hm0) ⟨32199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum383 (mem161 Elkies28.K28Q036.datum383 hm1) ⟨32200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum384 (mem161 Elkies28.K28Q036.datum384 hm2) ⟨32201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139003

namespace Row139004
local instance : Fact (Nat.Prime 379459) := ⟨Elkies28.K28Q036.datum385.prime⟩
noncomputable def split : SplitData 379459 where
  t0 := Elkies28.K28Q036.datum385.translatedRoot
  t1 := Elkies28.K28Q036.datum386.translatedRoot
  t2 := Elkies28.K28Q036.datum387.translatedRoot
  exponent := Elkies28.K28Q036.datum385.exponent
  root0 := Elkies28.K28Q036.datum385.root
  root1 := Elkies28.K28Q036.datum386.root
  root2 := Elkies28.K28Q036.datum387.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32202, by decide⟩ ⟨32203, by decide⟩ ⟨32204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139004) = [(32202, 2), (32203, 2), (32204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum385 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum386 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum387 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum385 (mem161 Elkies28.K28Q036.datum385 hm0) ⟨32202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum386 (mem161 Elkies28.K28Q036.datum386 hm1) ⟨32203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum387 (mem161 Elkies28.K28Q036.datum387 hm2) ⟨32204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139004

namespace Row139005
local instance : Fact (Nat.Prime 379513) := ⟨Elkies28.K28Q036.datum388.prime⟩
noncomputable def split : SplitData 379513 where
  t0 := Elkies28.K28Q036.datum388.translatedRoot
  t1 := Elkies28.K28Q036.datum389.translatedRoot
  t2 := Elkies28.K28Q036.datum390.translatedRoot
  exponent := Elkies28.K28Q036.datum388.exponent
  root0 := Elkies28.K28Q036.datum388.root
  root1 := Elkies28.K28Q036.datum389.root
  root2 := Elkies28.K28Q036.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32205, by decide⟩ ⟨32206, by decide⟩ ⟨32207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139005) = [(32205, 2), (32206, 2), (32207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum388 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum389 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum390 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum388 (mem161 Elkies28.K28Q036.datum388 hm0) ⟨32205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum389 (mem161 Elkies28.K28Q036.datum389 hm1) ⟨32206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum390 (mem161 Elkies28.K28Q036.datum390 hm2) ⟨32207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139005

namespace Row139006
local instance : Fact (Nat.Prime 379597) := ⟨Elkies28.K28Q036.datum394.prime⟩
noncomputable def split : SplitData 379597 where
  t0 := Elkies28.K28Q036.datum394.translatedRoot
  t1 := Elkies28.K28Q036.datum395.translatedRoot
  t2 := Elkies28.K28Q036.datum396.translatedRoot
  exponent := Elkies28.K28Q036.datum394.exponent
  root0 := Elkies28.K28Q036.datum394.root
  root1 := Elkies28.K28Q036.datum395.root
  root2 := Elkies28.K28Q036.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32211, by decide⟩ ⟨32212, by decide⟩ ⟨32213, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139006) = [(32211, 2), (32212, 2), (32213, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum394 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum395 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q036.datum396 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q036.datum394 (mem161 Elkies28.K28Q036.datum394 hm0) ⟨32211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum395 (mem161 Elkies28.K28Q036.datum395 hm1) ⟨32212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q036.datum396 (mem161 Elkies28.K28Q036.datum396 hm2) ⟨32213, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139006

namespace Row139007
local instance : Fact (Nat.Prime 379663) := ⟨Elkies28.K28Q037.datum000.prime⟩
noncomputable def split : SplitData 379663 where
  t0 := Elkies28.K28Q037.datum000.translatedRoot
  t1 := Elkies28.K28Q037.datum001.translatedRoot
  t2 := Elkies28.K28Q037.datum002.translatedRoot
  exponent := Elkies28.K28Q037.datum000.exponent
  root0 := Elkies28.K28Q037.datum000.root
  root1 := Elkies28.K28Q037.datum001.root
  root2 := Elkies28.K28Q037.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32217, by decide⟩ ⟨32218, by decide⟩ ⟨32219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139007) = [(32217, 2), (32218, 2), (32219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum000 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum001 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum002 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum000 (mem161 Elkies28.K28Q037.datum000 hm0) ⟨32217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum001 (mem161 Elkies28.K28Q037.datum001 hm1) ⟨32218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum002 (mem161 Elkies28.K28Q037.datum002 hm2) ⟨32219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139007

namespace Row139008
local instance : Fact (Nat.Prime 379777) := ⟨Elkies28.K28Q037.datum011.prime⟩
noncomputable def split : SplitData 379777 where
  t0 := Elkies28.K28Q037.datum011.translatedRoot
  t1 := Elkies28.K28Q037.datum012.translatedRoot
  t2 := Elkies28.K28Q037.datum013.translatedRoot
  exponent := Elkies28.K28Q037.datum011.exponent
  root0 := Elkies28.K28Q037.datum011.root
  root1 := Elkies28.K28Q037.datum012.root
  root2 := Elkies28.K28Q037.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32228, by decide⟩ ⟨32229, by decide⟩ ⟨32230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139008) = [(32228, 2), (32229, 2), (32230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum011 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum012 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum013 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum011 (mem161 Elkies28.K28Q037.datum011 hm0) ⟨32228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum012 (mem161 Elkies28.K28Q037.datum012 hm1) ⟨32229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum013 (mem161 Elkies28.K28Q037.datum013 hm2) ⟨32230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139008

namespace Row139009
local instance : Fact (Nat.Prime 379903) := ⟨Elkies28.K28Q037.datum020.prime⟩
noncomputable def split : SplitData 379903 where
  t0 := Elkies28.K28Q037.datum020.translatedRoot
  t1 := Elkies28.K28Q037.datum021.translatedRoot
  t2 := Elkies28.K28Q037.datum022.translatedRoot
  exponent := Elkies28.K28Q037.datum020.exponent
  root0 := Elkies28.K28Q037.datum020.root
  root1 := Elkies28.K28Q037.datum021.root
  root2 := Elkies28.K28Q037.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32237, by decide⟩ ⟨32238, by decide⟩ ⟨32239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139009) = [(32237, 2), (32238, 2), (32239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum020 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum021 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum022 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum020 (mem161 Elkies28.K28Q037.datum020 hm0) ⟨32237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum021 (mem161 Elkies28.K28Q037.datum021 hm1) ⟨32238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum022 (mem161 Elkies28.K28Q037.datum022 hm2) ⟨32239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139009

namespace Row139010
local instance : Fact (Nat.Prime 379909) := ⟨Elkies28.K28Q037.datum023.prime⟩
noncomputable def split : SplitData 379909 where
  t0 := Elkies28.K28Q037.datum023.translatedRoot
  t1 := Elkies28.K28Q037.datum024.translatedRoot
  t2 := Elkies28.K28Q037.datum025.translatedRoot
  exponent := Elkies28.K28Q037.datum023.exponent
  root0 := Elkies28.K28Q037.datum023.root
  root1 := Elkies28.K28Q037.datum024.root
  root2 := Elkies28.K28Q037.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32240, by decide⟩ ⟨32241, by decide⟩ ⟨32242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139010) = [(32240, 2), (32241, 2), (32242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum023 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum024 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum025 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum023 (mem161 Elkies28.K28Q037.datum023 hm0) ⟨32240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum024 (mem161 Elkies28.K28Q037.datum024 hm1) ⟨32241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum025 (mem161 Elkies28.K28Q037.datum025 hm2) ⟨32242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139010

namespace Row139011
local instance : Fact (Nat.Prime 379927) := ⟨Elkies28.K28Q037.datum026.prime⟩
noncomputable def split : SplitData 379927 where
  t0 := Elkies28.K28Q037.datum026.translatedRoot
  t1 := Elkies28.K28Q037.datum027.translatedRoot
  t2 := Elkies28.K28Q037.datum028.translatedRoot
  exponent := Elkies28.K28Q037.datum026.exponent
  root0 := Elkies28.K28Q037.datum026.root
  root1 := Elkies28.K28Q037.datum027.root
  root2 := Elkies28.K28Q037.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32243, by decide⟩ ⟨32244, by decide⟩ ⟨32245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139011) = [(32243, 2), (32244, 2), (32245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum026 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum027 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum028 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum026 (mem161 Elkies28.K28Q037.datum026 hm0) ⟨32243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum027 (mem161 Elkies28.K28Q037.datum027 hm1) ⟨32244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum028 (mem161 Elkies28.K28Q037.datum028 hm2) ⟨32245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139011

namespace Row139012
local instance : Fact (Nat.Prime 380231) := ⟨Elkies28.K28Q037.datum041.prime⟩
noncomputable def split : SplitData 380231 where
  t0 := Elkies28.K28Q037.datum041.translatedRoot
  t1 := Elkies28.K28Q037.datum042.translatedRoot
  t2 := Elkies28.K28Q037.datum043.translatedRoot
  exponent := Elkies28.K28Q037.datum041.exponent
  root0 := Elkies28.K28Q037.datum041.root
  root1 := Elkies28.K28Q037.datum042.root
  root2 := Elkies28.K28Q037.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32258, by decide⟩ ⟨32259, by decide⟩ ⟨32260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139012) = [(32258, 2), (32259, 2), (32260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum041 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum042 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum043 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum041 (mem161 Elkies28.K28Q037.datum041 hm0) ⟨32258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum042 (mem161 Elkies28.K28Q037.datum042 hm1) ⟨32259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum043 (mem161 Elkies28.K28Q037.datum043 hm2) ⟨32260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139012

namespace Row139013
local instance : Fact (Nat.Prime 380291) := ⟨Elkies28.K28Q037.datum047.prime⟩
noncomputable def split : SplitData 380291 where
  t0 := Elkies28.K28Q037.datum047.translatedRoot
  t1 := Elkies28.K28Q037.datum048.translatedRoot
  t2 := Elkies28.K28Q037.datum049.translatedRoot
  exponent := Elkies28.K28Q037.datum047.exponent
  root0 := Elkies28.K28Q037.datum047.root
  root1 := Elkies28.K28Q037.datum048.root
  root2 := Elkies28.K28Q037.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32264, by decide⟩ ⟨32265, by decide⟩ ⟨32266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139013) = [(32264, 2), (32265, 2), (32266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum047 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum048 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum049 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum047 (mem161 Elkies28.K28Q037.datum047 hm0) ⟨32264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum048 (mem161 Elkies28.K28Q037.datum048 hm1) ⟨32265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum049 (mem161 Elkies28.K28Q037.datum049 hm2) ⟨32266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139013

namespace Row139014
local instance : Fact (Nat.Prime 380447) := ⟨Elkies28.K28Q037.datum054.prime⟩
noncomputable def split : SplitData 380447 where
  t0 := Elkies28.K28Q037.datum054.translatedRoot
  t1 := Elkies28.K28Q037.datum055.translatedRoot
  t2 := Elkies28.K28Q037.datum056.translatedRoot
  exponent := Elkies28.K28Q037.datum054.exponent
  root0 := Elkies28.K28Q037.datum054.root
  root1 := Elkies28.K28Q037.datum055.root
  root2 := Elkies28.K28Q037.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32271, by decide⟩ ⟨32272, by decide⟩ ⟨32273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139014) = [(32271, 2), (32272, 2), (32273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum054 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum055 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum056 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum054 (mem161 Elkies28.K28Q037.datum054 hm0) ⟨32271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum055 (mem161 Elkies28.K28Q037.datum055 hm1) ⟨32272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum056 (mem161 Elkies28.K28Q037.datum056 hm2) ⟨32273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139014

namespace Row139015
local instance : Fact (Nat.Prime 380503) := ⟨Elkies28.K28Q037.datum059.prime⟩
noncomputable def split : SplitData 380503 where
  t0 := Elkies28.K28Q037.datum059.translatedRoot
  t1 := Elkies28.K28Q037.datum060.translatedRoot
  t2 := Elkies28.K28Q037.datum061.translatedRoot
  exponent := Elkies28.K28Q037.datum059.exponent
  root0 := Elkies28.K28Q037.datum059.root
  root1 := Elkies28.K28Q037.datum060.root
  root2 := Elkies28.K28Q037.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32276, by decide⟩ ⟨32277, by decide⟩ ⟨32278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139015) = [(32276, 2), (32277, 2), (32278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum059 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum060 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum061 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum059 (mem161 Elkies28.K28Q037.datum059 hm0) ⟨32276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum060 (mem161 Elkies28.K28Q037.datum060 hm1) ⟨32277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum061 (mem161 Elkies28.K28Q037.datum061 hm2) ⟨32278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139015

namespace Row139016
local instance : Fact (Nat.Prime 380621) := ⟨Elkies28.K28Q037.datum064.prime⟩
noncomputable def split : SplitData 380621 where
  t0 := Elkies28.K28Q037.datum064.translatedRoot
  t1 := Elkies28.K28Q037.datum065.translatedRoot
  t2 := Elkies28.K28Q037.datum066.translatedRoot
  exponent := Elkies28.K28Q037.datum064.exponent
  root0 := Elkies28.K28Q037.datum064.root
  root1 := Elkies28.K28Q037.datum065.root
  root2 := Elkies28.K28Q037.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32281, by decide⟩ ⟨32282, by decide⟩ ⟨32283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139016) = [(32281, 2), (32282, 2), (32283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum064 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum065 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum066 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum064 (mem161 Elkies28.K28Q037.datum064 hm0) ⟨32281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum065 (mem161 Elkies28.K28Q037.datum065 hm1) ⟨32282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum066 (mem161 Elkies28.K28Q037.datum066 hm2) ⟨32283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139016

namespace Row139017
local instance : Fact (Nat.Prime 380651) := ⟨Elkies28.K28Q037.datum070.prime⟩
noncomputable def split : SplitData 380651 where
  t0 := Elkies28.K28Q037.datum070.translatedRoot
  t1 := Elkies28.K28Q037.datum071.translatedRoot
  t2 := Elkies28.K28Q037.datum072.translatedRoot
  exponent := Elkies28.K28Q037.datum070.exponent
  root0 := Elkies28.K28Q037.datum070.root
  root1 := Elkies28.K28Q037.datum071.root
  root2 := Elkies28.K28Q037.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32287, by decide⟩ ⟨32288, by decide⟩ ⟨32289, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139017) = [(32287, 2), (32288, 2), (32289, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum070 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum071 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum072 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum070 (mem161 Elkies28.K28Q037.datum070 hm0) ⟨32287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum071 (mem161 Elkies28.K28Q037.datum071 hm1) ⟨32288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum072 (mem161 Elkies28.K28Q037.datum072 hm2) ⟨32289, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139017

namespace Row139018
local instance : Fact (Nat.Prime 380729) := ⟨Elkies28.K28Q037.datum075.prime⟩
noncomputable def split : SplitData 380729 where
  t0 := Elkies28.K28Q037.datum075.translatedRoot
  t1 := Elkies28.K28Q037.datum076.translatedRoot
  t2 := Elkies28.K28Q037.datum077.translatedRoot
  exponent := Elkies28.K28Q037.datum075.exponent
  root0 := Elkies28.K28Q037.datum075.root
  root1 := Elkies28.K28Q037.datum076.root
  root2 := Elkies28.K28Q037.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32292, by decide⟩ ⟨32293, by decide⟩ ⟨32294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139018) = [(32292, 2), (32293, 2), (32294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum075 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum076 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum077 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum075 (mem161 Elkies28.K28Q037.datum075 hm0) ⟨32292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum076 (mem161 Elkies28.K28Q037.datum076 hm1) ⟨32293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum077 (mem161 Elkies28.K28Q037.datum077 hm2) ⟨32294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139018

namespace Row139019
local instance : Fact (Nat.Prime 380797) := ⟨Elkies28.K28Q037.datum079.prime⟩
noncomputable def split : SplitData 380797 where
  t0 := Elkies28.K28Q037.datum079.translatedRoot
  t1 := Elkies28.K28Q037.datum080.translatedRoot
  t2 := Elkies28.K28Q037.datum081.translatedRoot
  exponent := Elkies28.K28Q037.datum079.exponent
  root0 := Elkies28.K28Q037.datum079.root
  root1 := Elkies28.K28Q037.datum080.root
  root2 := Elkies28.K28Q037.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32296, by decide⟩ ⟨32297, by decide⟩ ⟨32298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139019) = [(32296, 2), (32297, 2), (32298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum079 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum080 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum081 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum079 (mem161 Elkies28.K28Q037.datum079 hm0) ⟨32296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum080 (mem161 Elkies28.K28Q037.datum080 hm1) ⟨32297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum081 (mem161 Elkies28.K28Q037.datum081 hm2) ⟨32298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139019

namespace Row139020
local instance : Fact (Nat.Prime 380839) := ⟨Elkies28.K28Q037.datum084.prime⟩
noncomputable def split : SplitData 380839 where
  t0 := Elkies28.K28Q037.datum084.translatedRoot
  t1 := Elkies28.K28Q037.datum085.translatedRoot
  t2 := Elkies28.K28Q037.datum086.translatedRoot
  exponent := Elkies28.K28Q037.datum084.exponent
  root0 := Elkies28.K28Q037.datum084.root
  root1 := Elkies28.K28Q037.datum085.root
  root2 := Elkies28.K28Q037.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32301, by decide⟩ ⟨32302, by decide⟩ ⟨32303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139020) = [(32301, 2), (32302, 2), (32303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum084 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum085 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum086 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum084 (mem161 Elkies28.K28Q037.datum084 hm0) ⟨32301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum085 (mem161 Elkies28.K28Q037.datum085 hm1) ⟨32302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum086 (mem161 Elkies28.K28Q037.datum086 hm2) ⟨32303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139020

namespace Row139021
local instance : Fact (Nat.Prime 380867) := ⟨Elkies28.K28Q037.datum088.prime⟩
noncomputable def split : SplitData 380867 where
  t0 := Elkies28.K28Q037.datum088.translatedRoot
  t1 := Elkies28.K28Q037.datum089.translatedRoot
  t2 := Elkies28.K28Q037.datum090.translatedRoot
  exponent := Elkies28.K28Q037.datum088.exponent
  root0 := Elkies28.K28Q037.datum088.root
  root1 := Elkies28.K28Q037.datum089.root
  root2 := Elkies28.K28Q037.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32305, by decide⟩ ⟨32306, by decide⟩ ⟨32307, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139021) = [(32305, 2), (32306, 2), (32307, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum088 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum089 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum090 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum088 (mem161 Elkies28.K28Q037.datum088 hm0) ⟨32305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum089 (mem161 Elkies28.K28Q037.datum089 hm1) ⟨32306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum090 (mem161 Elkies28.K28Q037.datum090 hm2) ⟨32307, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139021

namespace Row139022
local instance : Fact (Nat.Prime 380909) := ⟨Elkies28.K28Q037.datum093.prime⟩
noncomputable def split : SplitData 380909 where
  t0 := Elkies28.K28Q037.datum093.translatedRoot
  t1 := Elkies28.K28Q037.datum094.translatedRoot
  t2 := Elkies28.K28Q037.datum095.translatedRoot
  exponent := Elkies28.K28Q037.datum093.exponent
  root0 := Elkies28.K28Q037.datum093.root
  root1 := Elkies28.K28Q037.datum094.root
  root2 := Elkies28.K28Q037.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32310, by decide⟩ ⟨32311, by decide⟩ ⟨32312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139022) = [(32310, 2), (32311, 2), (32312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum093 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum094 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum095 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum093 (mem161 Elkies28.K28Q037.datum093 hm0) ⟨32310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum094 (mem161 Elkies28.K28Q037.datum094 hm1) ⟨32311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum095 (mem161 Elkies28.K28Q037.datum095 hm2) ⟨32312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139022

namespace Row139023
local instance : Fact (Nat.Prime 381001) := ⟨Elkies28.K28Q037.datum102.prime⟩
noncomputable def split : SplitData 381001 where
  t0 := Elkies28.K28Q037.datum102.translatedRoot
  t1 := Elkies28.K28Q037.datum103.translatedRoot
  t2 := Elkies28.K28Q037.datum104.translatedRoot
  exponent := Elkies28.K28Q037.datum102.exponent
  root0 := Elkies28.K28Q037.datum102.root
  root1 := Elkies28.K28Q037.datum103.root
  root2 := Elkies28.K28Q037.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32319, by decide⟩ ⟨32320, by decide⟩ ⟨32321, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139023) = [(32319, 2), (32320, 2), (32321, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum102 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum103 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum104 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum102 (mem161 Elkies28.K28Q037.datum102 hm0) ⟨32319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum103 (mem161 Elkies28.K28Q037.datum103 hm1) ⟨32320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum104 (mem161 Elkies28.K28Q037.datum104 hm2) ⟨32321, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139023

namespace Row139024
local instance : Fact (Nat.Prime 381233) := ⟨Elkies28.K28Q037.datum112.prime⟩
noncomputable def split : SplitData 381233 where
  t0 := Elkies28.K28Q037.datum112.translatedRoot
  t1 := Elkies28.K28Q037.datum113.translatedRoot
  t2 := Elkies28.K28Q037.datum114.translatedRoot
  exponent := Elkies28.K28Q037.datum112.exponent
  root0 := Elkies28.K28Q037.datum112.root
  root1 := Elkies28.K28Q037.datum113.root
  root2 := Elkies28.K28Q037.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32329, by decide⟩ ⟨32330, by decide⟩ ⟨32331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139024) = [(32329, 2), (32330, 2), (32331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum112 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum113 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum114 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum112 (mem161 Elkies28.K28Q037.datum112 hm0) ⟨32329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum113 (mem161 Elkies28.K28Q037.datum113 hm1) ⟨32330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum114 (mem161 Elkies28.K28Q037.datum114 hm2) ⟨32331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139024

namespace Row139025
local instance : Fact (Nat.Prime 381373) := ⟨Elkies28.K28Q037.datum121.prime⟩
noncomputable def split : SplitData 381373 where
  t0 := Elkies28.K28Q037.datum121.translatedRoot
  t1 := Elkies28.K28Q037.datum122.translatedRoot
  t2 := Elkies28.K28Q037.datum123.translatedRoot
  exponent := Elkies28.K28Q037.datum121.exponent
  root0 := Elkies28.K28Q037.datum121.root
  root1 := Elkies28.K28Q037.datum122.root
  root2 := Elkies28.K28Q037.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32338, by decide⟩ ⟨32339, by decide⟩ ⟨32340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139025) = [(32338, 2), (32339, 2), (32340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum121 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum122 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum123 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum121 (mem161 Elkies28.K28Q037.datum121 hm0) ⟨32338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum122 (mem161 Elkies28.K28Q037.datum122 hm1) ⟨32339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum123 (mem161 Elkies28.K28Q037.datum123 hm2) ⟨32340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139025

namespace Row139026
local instance : Fact (Nat.Prime 381439) := ⟨Elkies28.K28Q037.datum126.prime⟩
noncomputable def split : SplitData 381439 where
  t0 := Elkies28.K28Q037.datum126.translatedRoot
  t1 := Elkies28.K28Q037.datum127.translatedRoot
  t2 := Elkies28.K28Q037.datum128.translatedRoot
  exponent := Elkies28.K28Q037.datum126.exponent
  root0 := Elkies28.K28Q037.datum126.root
  root1 := Elkies28.K28Q037.datum127.root
  root2 := Elkies28.K28Q037.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32343, by decide⟩ ⟨32344, by decide⟩ ⟨32345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139026) = [(32343, 2), (32344, 2), (32345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum126 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum127 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum128 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum126 (mem161 Elkies28.K28Q037.datum126 hm0) ⟨32343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum127 (mem161 Elkies28.K28Q037.datum127 hm1) ⟨32344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum128 (mem161 Elkies28.K28Q037.datum128 hm2) ⟨32345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139026

namespace Row139027
local instance : Fact (Nat.Prime 381487) := ⟨Elkies28.K28Q037.datum131.prime⟩
noncomputable def split : SplitData 381487 where
  t0 := Elkies28.K28Q037.datum131.translatedRoot
  t1 := Elkies28.K28Q037.datum132.translatedRoot
  t2 := Elkies28.K28Q037.datum133.translatedRoot
  exponent := Elkies28.K28Q037.datum131.exponent
  root0 := Elkies28.K28Q037.datum131.root
  root1 := Elkies28.K28Q037.datum132.root
  root2 := Elkies28.K28Q037.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32348, by decide⟩ ⟨32349, by decide⟩ ⟨32350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139027) = [(32348, 2), (32349, 2), (32350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum131 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum132 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum133 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum131 (mem161 Elkies28.K28Q037.datum131 hm0) ⟨32348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum132 (mem161 Elkies28.K28Q037.datum132 hm1) ⟨32349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum133 (mem161 Elkies28.K28Q037.datum133 hm2) ⟨32350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139027

namespace Row139028
local instance : Fact (Nat.Prime 381523) := ⟨Elkies28.K28Q037.datum135.prime⟩
noncomputable def split : SplitData 381523 where
  t0 := Elkies28.K28Q037.datum135.translatedRoot
  t1 := Elkies28.K28Q037.datum136.translatedRoot
  t2 := Elkies28.K28Q037.datum137.translatedRoot
  exponent := Elkies28.K28Q037.datum135.exponent
  root0 := Elkies28.K28Q037.datum135.root
  root1 := Elkies28.K28Q037.datum136.root
  root2 := Elkies28.K28Q037.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32352, by decide⟩ ⟨32353, by decide⟩ ⟨32354, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139028) = [(32352, 2), (32353, 2), (32354, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum135 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum136 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum137 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum135 (mem161 Elkies28.K28Q037.datum135 hm0) ⟨32352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum136 (mem161 Elkies28.K28Q037.datum136 hm1) ⟨32353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum137 (mem161 Elkies28.K28Q037.datum137 hm2) ⟨32354, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139028

namespace Row139029
local instance : Fact (Nat.Prime 381527) := ⟨Elkies28.K28Q037.datum138.prime⟩
noncomputable def split : SplitData 381527 where
  t0 := Elkies28.K28Q037.datum138.translatedRoot
  t1 := Elkies28.K28Q037.datum139.translatedRoot
  t2 := Elkies28.K28Q037.datum140.translatedRoot
  exponent := Elkies28.K28Q037.datum138.exponent
  root0 := Elkies28.K28Q037.datum138.root
  root1 := Elkies28.K28Q037.datum139.root
  root2 := Elkies28.K28Q037.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32355, by decide⟩ ⟨32356, by decide⟩ ⟨32357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139029) = [(32355, 2), (32356, 2), (32357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum138 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum139 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum140 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum138 (mem161 Elkies28.K28Q037.datum138 hm0) ⟨32355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum139 (mem161 Elkies28.K28Q037.datum139 hm1) ⟨32356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum140 (mem161 Elkies28.K28Q037.datum140 hm2) ⟨32357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139029

namespace Row139030
local instance : Fact (Nat.Prime 381629) := ⟨Elkies28.K28Q037.datum146.prime⟩
noncomputable def split : SplitData 381629 where
  t0 := Elkies28.K28Q037.datum146.translatedRoot
  t1 := Elkies28.K28Q037.datum147.translatedRoot
  t2 := Elkies28.K28Q037.datum148.translatedRoot
  exponent := Elkies28.K28Q037.datum146.exponent
  root0 := Elkies28.K28Q037.datum146.root
  root1 := Elkies28.K28Q037.datum147.root
  root2 := Elkies28.K28Q037.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32363, by decide⟩ ⟨32364, by decide⟩ ⟨32365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139030) = [(32363, 2), (32364, 2), (32365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum146 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum147 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum148 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum146 (mem161 Elkies28.K28Q037.datum146 hm0) ⟨32363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum147 (mem161 Elkies28.K28Q037.datum147 hm1) ⟨32364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum148 (mem161 Elkies28.K28Q037.datum148 hm2) ⟨32365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139030

namespace Row139031
local instance : Fact (Nat.Prime 381737) := ⟨Elkies28.K28Q037.datum154.prime⟩
noncomputable def split : SplitData 381737 where
  t0 := Elkies28.K28Q037.datum154.translatedRoot
  t1 := Elkies28.K28Q037.datum155.translatedRoot
  t2 := Elkies28.K28Q037.datum156.translatedRoot
  exponent := Elkies28.K28Q037.datum154.exponent
  root0 := Elkies28.K28Q037.datum154.root
  root1 := Elkies28.K28Q037.datum155.root
  root2 := Elkies28.K28Q037.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32371, by decide⟩ ⟨32372, by decide⟩ ⟨32373, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139031) = [(32371, 2), (32372, 2), (32373, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum154 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum155 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum156 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum154 (mem161 Elkies28.K28Q037.datum154 hm0) ⟨32371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum155 (mem161 Elkies28.K28Q037.datum155 hm1) ⟨32372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum156 (mem161 Elkies28.K28Q037.datum156 hm2) ⟨32373, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139031

namespace Row139032
local instance : Fact (Nat.Prime 381757) := ⟨Elkies28.K28Q037.datum158.prime⟩
noncomputable def split : SplitData 381757 where
  t0 := Elkies28.K28Q037.datum158.translatedRoot
  t1 := Elkies28.K28Q037.datum159.translatedRoot
  t2 := Elkies28.K28Q037.datum160.translatedRoot
  exponent := Elkies28.K28Q037.datum158.exponent
  root0 := Elkies28.K28Q037.datum158.root
  root1 := Elkies28.K28Q037.datum159.root
  root2 := Elkies28.K28Q037.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32375, by decide⟩ ⟨32376, by decide⟩ ⟨32377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139032) = [(32375, 2), (32376, 2), (32377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum158 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum159 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum160 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum158 (mem161 Elkies28.K28Q037.datum158 hm0) ⟨32375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum159 (mem161 Elkies28.K28Q037.datum159 hm1) ⟨32376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum160 (mem161 Elkies28.K28Q037.datum160 hm2) ⟨32377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139032

namespace Row139033
local instance : Fact (Nat.Prime 381791) := ⟨Elkies28.K28Q037.datum161.prime⟩
noncomputable def split : SplitData 381791 where
  t0 := Elkies28.K28Q037.datum161.translatedRoot
  t1 := Elkies28.K28Q037.datum162.translatedRoot
  t2 := Elkies28.K28Q037.datum163.translatedRoot
  exponent := Elkies28.K28Q037.datum161.exponent
  root0 := Elkies28.K28Q037.datum161.root
  root1 := Elkies28.K28Q037.datum162.root
  root2 := Elkies28.K28Q037.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32378, by decide⟩ ⟨32379, by decide⟩ ⟨32380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139033) = [(32378, 2), (32379, 2), (32380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum161 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum162 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum163 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum161 (mem161 Elkies28.K28Q037.datum161 hm0) ⟨32378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum162 (mem161 Elkies28.K28Q037.datum162 hm1) ⟨32379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum163 (mem161 Elkies28.K28Q037.datum163 hm2) ⟨32380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139033

namespace Row139034
local instance : Fact (Nat.Prime 381793) := ⟨Elkies28.K28Q037.datum164.prime⟩
noncomputable def split : SplitData 381793 where
  t0 := Elkies28.K28Q037.datum164.translatedRoot
  t1 := Elkies28.K28Q037.datum165.translatedRoot
  t2 := Elkies28.K28Q037.datum166.translatedRoot
  exponent := Elkies28.K28Q037.datum164.exponent
  root0 := Elkies28.K28Q037.datum164.root
  root1 := Elkies28.K28Q037.datum165.root
  root2 := Elkies28.K28Q037.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32381, by decide⟩ ⟨32382, by decide⟩ ⟨32383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139034) = [(32381, 2), (32382, 2), (32383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum164 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum165 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum166 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum164 (mem161 Elkies28.K28Q037.datum164 hm0) ⟨32381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum165 (mem161 Elkies28.K28Q037.datum165 hm1) ⟨32382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum166 (mem161 Elkies28.K28Q037.datum166 hm2) ⟨32383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139034

namespace Row139035
local instance : Fact (Nat.Prime 381911) := ⟨Elkies28.K28Q037.datum171.prime⟩
noncomputable def split : SplitData 381911 where
  t0 := Elkies28.K28Q037.datum171.translatedRoot
  t1 := Elkies28.K28Q037.datum172.translatedRoot
  t2 := Elkies28.K28Q037.datum173.translatedRoot
  exponent := Elkies28.K28Q037.datum171.exponent
  root0 := Elkies28.K28Q037.datum171.root
  root1 := Elkies28.K28Q037.datum172.root
  root2 := Elkies28.K28Q037.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32388, by decide⟩ ⟨32389, by decide⟩ ⟨32390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139035) = [(32388, 2), (32389, 2), (32390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum171 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum172 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum173 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum171 (mem161 Elkies28.K28Q037.datum171 hm0) ⟨32388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum172 (mem161 Elkies28.K28Q037.datum172 hm1) ⟨32389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum173 (mem161 Elkies28.K28Q037.datum173 hm2) ⟨32390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139035

namespace Row139036
local instance : Fact (Nat.Prime 381943) := ⟨Elkies28.K28Q037.datum175.prime⟩
noncomputable def split : SplitData 381943 where
  t0 := Elkies28.K28Q037.datum175.translatedRoot
  t1 := Elkies28.K28Q037.datum176.translatedRoot
  t2 := Elkies28.K28Q037.datum177.translatedRoot
  exponent := Elkies28.K28Q037.datum175.exponent
  root0 := Elkies28.K28Q037.datum175.root
  root1 := Elkies28.K28Q037.datum176.root
  root2 := Elkies28.K28Q037.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32392, by decide⟩ ⟨32393, by decide⟩ ⟨32394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139036) = [(32392, 2), (32393, 2), (32394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum175 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum176 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum177 ∈ Elkies28.K28C161.rawData := by simp [Elkies28.K28C161.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum175 (mem161 Elkies28.K28Q037.datum175 hm0) ⟨32392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum176 (mem161 Elkies28.K28Q037.datum176 hm1) ⟨32393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum177 (mem161 Elkies28.K28Q037.datum177 hm2) ⟨32394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139036

namespace Row139037
local instance : Fact (Nat.Prime 382069) := ⟨Elkies28.K28Q037.datum185.prime⟩
noncomputable def split : SplitData 382069 where
  t0 := Elkies28.K28Q037.datum185.translatedRoot
  t1 := Elkies28.K28Q037.datum186.translatedRoot
  t2 := Elkies28.K28Q037.datum187.translatedRoot
  exponent := Elkies28.K28Q037.datum185.exponent
  root0 := Elkies28.K28Q037.datum185.root
  root1 := Elkies28.K28Q037.datum186.root
  root2 := Elkies28.K28Q037.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32402, by decide⟩ ⟨32403, by decide⟩ ⟨32404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139037) = [(32402, 2), (32403, 2), (32404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum185 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum186 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum187 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum185 (mem162 Elkies28.K28Q037.datum185 hm0) ⟨32402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum186 (mem162 Elkies28.K28Q037.datum186 hm1) ⟨32403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum187 (mem162 Elkies28.K28Q037.datum187 hm2) ⟨32404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139037

namespace Row139038
local instance : Fact (Nat.Prime 382073) := ⟨Elkies28.K28Q037.datum188.prime⟩
noncomputable def split : SplitData 382073 where
  t0 := Elkies28.K28Q037.datum188.translatedRoot
  t1 := Elkies28.K28Q037.datum189.translatedRoot
  t2 := Elkies28.K28Q037.datum190.translatedRoot
  exponent := Elkies28.K28Q037.datum188.exponent
  root0 := Elkies28.K28Q037.datum188.root
  root1 := Elkies28.K28Q037.datum189.root
  root2 := Elkies28.K28Q037.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32405, by decide⟩ ⟨32406, by decide⟩ ⟨32407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139038) = [(32405, 2), (32406, 2), (32407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum188 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum189 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum190 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum188 (mem162 Elkies28.K28Q037.datum188 hm0) ⟨32405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum189 (mem162 Elkies28.K28Q037.datum189 hm1) ⟨32406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum190 (mem162 Elkies28.K28Q037.datum190 hm2) ⟨32407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139038

namespace Row139039
local instance : Fact (Nat.Prime 382171) := ⟨Elkies28.K28Q037.datum194.prime⟩
noncomputable def split : SplitData 382171 where
  t0 := Elkies28.K28Q037.datum194.translatedRoot
  t1 := Elkies28.K28Q037.datum195.translatedRoot
  t2 := Elkies28.K28Q037.datum196.translatedRoot
  exponent := Elkies28.K28Q037.datum194.exponent
  root0 := Elkies28.K28Q037.datum194.root
  root1 := Elkies28.K28Q037.datum195.root
  root2 := Elkies28.K28Q037.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32411, by decide⟩ ⟨32412, by decide⟩ ⟨32413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139039) = [(32411, 2), (32412, 2), (32413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum194 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum195 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum196 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum194 (mem162 Elkies28.K28Q037.datum194 hm0) ⟨32411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum195 (mem162 Elkies28.K28Q037.datum195 hm1) ⟨32412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum196 (mem162 Elkies28.K28Q037.datum196 hm2) ⟨32413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139039

namespace Row139040
local instance : Fact (Nat.Prime 382253) := ⟨Elkies28.K28Q037.datum199.prime⟩
noncomputable def split : SplitData 382253 where
  t0 := Elkies28.K28Q037.datum199.translatedRoot
  t1 := Elkies28.K28Q037.datum200.translatedRoot
  t2 := Elkies28.K28Q037.datum201.translatedRoot
  exponent := Elkies28.K28Q037.datum199.exponent
  root0 := Elkies28.K28Q037.datum199.root
  root1 := Elkies28.K28Q037.datum200.root
  root2 := Elkies28.K28Q037.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32416, by decide⟩ ⟨32417, by decide⟩ ⟨32418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139040) = [(32416, 2), (32417, 2), (32418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum199 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum200 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum201 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum199 (mem162 Elkies28.K28Q037.datum199 hm0) ⟨32416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum200 (mem162 Elkies28.K28Q037.datum200 hm1) ⟨32417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum201 (mem162 Elkies28.K28Q037.datum201 hm2) ⟨32418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139040

namespace Row139041
local instance : Fact (Nat.Prime 382271) := ⟨Elkies28.K28Q037.datum203.prime⟩
noncomputable def split : SplitData 382271 where
  t0 := Elkies28.K28Q037.datum203.translatedRoot
  t1 := Elkies28.K28Q037.datum204.translatedRoot
  t2 := Elkies28.K28Q037.datum205.translatedRoot
  exponent := Elkies28.K28Q037.datum203.exponent
  root0 := Elkies28.K28Q037.datum203.root
  root1 := Elkies28.K28Q037.datum204.root
  root2 := Elkies28.K28Q037.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32420, by decide⟩ ⟨32421, by decide⟩ ⟨32422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139041) = [(32420, 2), (32421, 2), (32422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum203 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum204 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum205 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum203 (mem162 Elkies28.K28Q037.datum203 hm0) ⟨32420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum204 (mem162 Elkies28.K28Q037.datum204 hm1) ⟨32421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum205 (mem162 Elkies28.K28Q037.datum205 hm2) ⟨32422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139041

namespace Row139042
local instance : Fact (Nat.Prime 382427) := ⟨Elkies28.K28Q037.datum211.prime⟩
noncomputable def split : SplitData 382427 where
  t0 := Elkies28.K28Q037.datum211.translatedRoot
  t1 := Elkies28.K28Q037.datum212.translatedRoot
  t2 := Elkies28.K28Q037.datum213.translatedRoot
  exponent := Elkies28.K28Q037.datum211.exponent
  root0 := Elkies28.K28Q037.datum211.root
  root1 := Elkies28.K28Q037.datum212.root
  root2 := Elkies28.K28Q037.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32428, by decide⟩ ⟨32429, by decide⟩ ⟨32430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139042) = [(32428, 2), (32429, 2), (32430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum211 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum212 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum213 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum211 (mem162 Elkies28.K28Q037.datum211 hm0) ⟨32428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum212 (mem162 Elkies28.K28Q037.datum212 hm1) ⟨32429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum213 (mem162 Elkies28.K28Q037.datum213 hm2) ⟨32430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139042

namespace Row139043
local instance : Fact (Nat.Prime 382457) := ⟨Elkies28.K28Q037.datum215.prime⟩
noncomputable def split : SplitData 382457 where
  t0 := Elkies28.K28Q037.datum215.translatedRoot
  t1 := Elkies28.K28Q037.datum216.translatedRoot
  t2 := Elkies28.K28Q037.datum217.translatedRoot
  exponent := Elkies28.K28Q037.datum215.exponent
  root0 := Elkies28.K28Q037.datum215.root
  root1 := Elkies28.K28Q037.datum216.root
  root2 := Elkies28.K28Q037.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32432, by decide⟩ ⟨32433, by decide⟩ ⟨32434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139043) = [(32432, 2), (32433, 2), (32434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum215 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum216 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum217 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum215 (mem162 Elkies28.K28Q037.datum215 hm0) ⟨32432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum216 (mem162 Elkies28.K28Q037.datum216 hm1) ⟨32433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum217 (mem162 Elkies28.K28Q037.datum217 hm2) ⟨32434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139043

namespace Row139044
local instance : Fact (Nat.Prime 382579) := ⟨Elkies28.K28Q037.datum223.prime⟩
noncomputable def split : SplitData 382579 where
  t0 := Elkies28.K28Q037.datum223.translatedRoot
  t1 := Elkies28.K28Q037.datum224.translatedRoot
  t2 := Elkies28.K28Q037.datum225.translatedRoot
  exponent := Elkies28.K28Q037.datum223.exponent
  root0 := Elkies28.K28Q037.datum223.root
  root1 := Elkies28.K28Q037.datum224.root
  root2 := Elkies28.K28Q037.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32440, by decide⟩ ⟨32441, by decide⟩ ⟨32442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139044) = [(32440, 2), (32441, 2), (32442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum223 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum224 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum225 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum223 (mem162 Elkies28.K28Q037.datum223 hm0) ⟨32440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum224 (mem162 Elkies28.K28Q037.datum224 hm1) ⟨32441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum225 (mem162 Elkies28.K28Q037.datum225 hm2) ⟨32442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139044

namespace Row139045
local instance : Fact (Nat.Prime 382663) := ⟨Elkies28.K28Q037.datum232.prime⟩
noncomputable def split : SplitData 382663 where
  t0 := Elkies28.K28Q037.datum232.translatedRoot
  t1 := Elkies28.K28Q037.datum233.translatedRoot
  t2 := Elkies28.K28Q037.datum234.translatedRoot
  exponent := Elkies28.K28Q037.datum232.exponent
  root0 := Elkies28.K28Q037.datum232.root
  root1 := Elkies28.K28Q037.datum233.root
  root2 := Elkies28.K28Q037.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32449, by decide⟩ ⟨32450, by decide⟩ ⟨32451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139045) = [(32449, 2), (32450, 2), (32451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum232 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum233 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum234 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum232 (mem162 Elkies28.K28Q037.datum232 hm0) ⟨32449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum233 (mem162 Elkies28.K28Q037.datum233 hm1) ⟨32450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum234 (mem162 Elkies28.K28Q037.datum234 hm2) ⟨32451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139045

namespace Row139046
local instance : Fact (Nat.Prime 382703) := ⟨Elkies28.K28Q037.datum235.prime⟩
noncomputable def split : SplitData 382703 where
  t0 := Elkies28.K28Q037.datum235.translatedRoot
  t1 := Elkies28.K28Q037.datum236.translatedRoot
  t2 := Elkies28.K28Q037.datum237.translatedRoot
  exponent := Elkies28.K28Q037.datum235.exponent
  root0 := Elkies28.K28Q037.datum235.root
  root1 := Elkies28.K28Q037.datum236.root
  root2 := Elkies28.K28Q037.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32452, by decide⟩ ⟨32453, by decide⟩ ⟨32454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139046) = [(32452, 2), (32453, 2), (32454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum235 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum236 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum237 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum235 (mem162 Elkies28.K28Q037.datum235 hm0) ⟨32452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum236 (mem162 Elkies28.K28Q037.datum236 hm1) ⟨32453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum237 (mem162 Elkies28.K28Q037.datum237 hm2) ⟨32454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139046

namespace Row139047
local instance : Fact (Nat.Prime 383081) := ⟨Elkies28.K28Q037.datum256.prime⟩
noncomputable def split : SplitData 383081 where
  t0 := Elkies28.K28Q037.datum256.translatedRoot
  t1 := Elkies28.K28Q037.datum257.translatedRoot
  t2 := Elkies28.K28Q037.datum258.translatedRoot
  exponent := Elkies28.K28Q037.datum256.exponent
  root0 := Elkies28.K28Q037.datum256.root
  root1 := Elkies28.K28Q037.datum257.root
  root2 := Elkies28.K28Q037.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨32473, by decide⟩ ⟨32474, by decide⟩ ⟨32475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139047) = [(32473, 2), (32474, 2), (32475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum256 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum257 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q037.datum258 ∈ Elkies28.K28C162.rawData := by simp [Elkies28.K28C162.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q037.datum256 (mem162 Elkies28.K28Q037.datum256 hm0) ⟨32473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum257 (mem162 Elkies28.K28Q037.datum257 hm1) ⟨32474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q037.datum258 (mem162 Elkies28.K28Q037.datum258 hm2) ⟨32475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139047

def part000 : List (Fin 149155) := [rowFin 138948, rowFin 138949, rowFin 138950, rowFin 138951, rowFin 138952, rowFin 138953, rowFin 138954, rowFin 138955, rowFin 138956, rowFin 138957]

def part001 : List (Fin 149155) := [rowFin 138958, rowFin 138959, rowFin 138960, rowFin 138961, rowFin 138962, rowFin 138963, rowFin 138964, rowFin 138965, rowFin 138966, rowFin 138967]

def part002 : List (Fin 149155) := [rowFin 138968, rowFin 138969, rowFin 138970, rowFin 138971, rowFin 138972, rowFin 138973, rowFin 138974, rowFin 138975, rowFin 138976, rowFin 138977]

def part003 : List (Fin 149155) := [rowFin 138978, rowFin 138979, rowFin 138980, rowFin 138981, rowFin 138982, rowFin 138983, rowFin 138984, rowFin 138985, rowFin 138986, rowFin 138987]

def part004 : List (Fin 149155) := [rowFin 138988, rowFin 138989, rowFin 138990, rowFin 138991, rowFin 138992, rowFin 138993, rowFin 138994, rowFin 138995, rowFin 138996, rowFin 138997]

def part005 : List (Fin 149155) := [rowFin 138998, rowFin 138999, rowFin 139000, rowFin 139001, rowFin 139002, rowFin 139003, rowFin 139004, rowFin 139005, rowFin 139006, rowFin 139007]

def part006 : List (Fin 149155) := [rowFin 139008, rowFin 139009, rowFin 139010, rowFin 139011, rowFin 139012, rowFin 139013, rowFin 139014, rowFin 139015, rowFin 139016, rowFin 139017]

def part007 : List (Fin 149155) := [rowFin 139018, rowFin 139019, rowFin 139020, rowFin 139021, rowFin 139022, rowFin 139023, rowFin 139024, rowFin 139025, rowFin 139026, rowFin 139027]

def part008 : List (Fin 149155) := [rowFin 139028, rowFin 139029, rowFin 139030, rowFin 139031, rowFin 139032, rowFin 139033, rowFin 139034, rowFin 139035, rowFin 139036, rowFin 139037]

def part009 : List (Fin 149155) := [rowFin 139038, rowFin 139039, rowFin 139040, rowFin 139041, rowFin 139042, rowFin 139043, rowFin 139044, rowFin 139045, rowFin 139046, rowFin 139047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138948.done (And.intro Row138949.done (And.intro Row138950.done (And.intro Row138951.done (And.intro Row138952.done (And.intro Row138953.done (And.intro Row138954.done (And.intro Row138955.done (And.intro Row138956.done (Row138957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138958.done (And.intro Row138959.done (And.intro Row138960.done (And.intro Row138961.done (And.intro Row138962.done (And.intro Row138963.done (And.intro Row138964.done (And.intro Row138965.done (And.intro Row138966.done (Row138967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138968.done (And.intro Row138969.done (And.intro Row138970.done (And.intro Row138971.done (And.intro Row138972.done (And.intro Row138973.done (And.intro Row138974.done (And.intro Row138975.done (And.intro Row138976.done (Row138977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138978.done (And.intro Row138979.done (And.intro Row138980.done (And.intro Row138981.done (And.intro Row138982.done (And.intro Row138983.done (And.intro Row138984.done (And.intro Row138985.done (And.intro Row138986.done (Row138987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138988.done (And.intro Row138989.done (And.intro Row138990.done (And.intro Row138991.done (And.intro Row138992.done (And.intro Row138993.done (And.intro Row138994.done (And.intro Row138995.done (And.intro Row138996.done (Row138997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138998.done (And.intro Row138999.done (And.intro Row139000.done (And.intro Row139001.done (And.intro Row139002.done (And.intro Row139003.done (And.intro Row139004.done (And.intro Row139005.done (And.intro Row139006.done (Row139007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139008.done (And.intro Row139009.done (And.intro Row139010.done (And.intro Row139011.done (And.intro Row139012.done (And.intro Row139013.done (And.intro Row139014.done (And.intro Row139015.done (And.intro Row139016.done (Row139017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139018.done (And.intro Row139019.done (And.intro Row139020.done (And.intro Row139021.done (And.intro Row139022.done (And.intro Row139023.done (And.intro Row139024.done (And.intro Row139025.done (And.intro Row139026.done (Row139027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139028.done (And.intro Row139029.done (And.intro Row139030.done (And.intro Row139031.done (And.intro Row139032.done (And.intro Row139033.done (And.intro Row139034.done (And.intro Row139035.done (And.intro Row139036.done (Row139037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139038.done (And.intro Row139039.done (And.intro Row139040.done (And.intro Row139041.done (And.intro Row139042.done (And.intro Row139043.done (And.intro Row139044.done (And.intro Row139045.done (And.intro Row139046.done (Row139047.done)))))))))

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
end Elkies28.ScalarShards.G054
