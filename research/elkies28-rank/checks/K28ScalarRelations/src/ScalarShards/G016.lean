import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R044
import roots.K28R045
import roots.K28R046
import roots.K28R047
import roots.K28R048

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G016
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem044 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C044.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem045 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C045.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem046 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C046.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem047 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C047.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N005.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))

private lemma mem048 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C048.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N006.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))

namespace Row135148
local instance : Fact (Nat.Prime 92671) := ⟨Elkies28.K28R044.datum151.prime⟩
noncomputable def split : SplitData 92671 where
  t0 := Elkies28.K28R044.datum151.translatedRoot
  t1 := Elkies28.K28R044.datum152.translatedRoot
  t2 := Elkies28.K28R044.datum153.translatedRoot
  exponent := Elkies28.K28R044.datum151.exponent
  root0 := Elkies28.K28R044.datum151.root
  root1 := Elkies28.K28R044.datum152.root
  root2 := Elkies28.K28R044.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8968, by decide⟩ ⟨8969, by decide⟩ ⟨8970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135148) = [(8968, 2), (8969, 2), (8970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum151 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum152 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum153 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum151 (mem044 Elkies28.K28R044.datum151 hm0) ⟨8968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum152 (mem044 Elkies28.K28R044.datum152 hm1) ⟨8969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum153 (mem044 Elkies28.K28R044.datum153 hm2) ⟨8970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135148

namespace Row135149
local instance : Fact (Nat.Prime 92737) := ⟨Elkies28.K28R044.datum156.prime⟩
noncomputable def split : SplitData 92737 where
  t0 := Elkies28.K28R044.datum156.translatedRoot
  t1 := Elkies28.K28R044.datum157.translatedRoot
  t2 := Elkies28.K28R044.datum158.translatedRoot
  exponent := Elkies28.K28R044.datum156.exponent
  root0 := Elkies28.K28R044.datum156.root
  root1 := Elkies28.K28R044.datum157.root
  root2 := Elkies28.K28R044.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8973, by decide⟩ ⟨8974, by decide⟩ ⟨8975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135149) = [(8973, 2), (8974, 2), (8975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum156 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum157 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum158 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum156 (mem044 Elkies28.K28R044.datum156 hm0) ⟨8973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum157 (mem044 Elkies28.K28R044.datum157 hm1) ⟨8974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum158 (mem044 Elkies28.K28R044.datum158 hm2) ⟨8975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135149

namespace Row135150
local instance : Fact (Nat.Prime 92789) := ⟨Elkies28.K28R044.datum163.prime⟩
noncomputable def split : SplitData 92789 where
  t0 := Elkies28.K28R044.datum163.translatedRoot
  t1 := Elkies28.K28R044.datum164.translatedRoot
  t2 := Elkies28.K28R044.datum165.translatedRoot
  exponent := Elkies28.K28R044.datum163.exponent
  root0 := Elkies28.K28R044.datum163.root
  root1 := Elkies28.K28R044.datum164.root
  root2 := Elkies28.K28R044.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8980, by decide⟩ ⟨8981, by decide⟩ ⟨8982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135150) = [(8980, 2), (8981, 2), (8982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum163 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum164 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum165 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum163 (mem044 Elkies28.K28R044.datum163 hm0) ⟨8980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum164 (mem044 Elkies28.K28R044.datum164 hm1) ⟨8981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum165 (mem044 Elkies28.K28R044.datum165 hm2) ⟨8982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135150

namespace Row135151
local instance : Fact (Nat.Prime 93053) := ⟨Elkies28.K28R044.datum178.prime⟩
noncomputable def split : SplitData 93053 where
  t0 := Elkies28.K28R044.datum178.translatedRoot
  t1 := Elkies28.K28R044.datum179.translatedRoot
  t2 := Elkies28.K28R044.datum180.translatedRoot
  exponent := Elkies28.K28R044.datum178.exponent
  root0 := Elkies28.K28R044.datum178.root
  root1 := Elkies28.K28R044.datum179.root
  root2 := Elkies28.K28R044.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨8995, by decide⟩ ⟨8996, by decide⟩ ⟨8997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135151) = [(8995, 2), (8996, 2), (8997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum178 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum179 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum180 ∈ Elkies28.K28C044.rawData := by simp [Elkies28.K28C044.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum178 (mem044 Elkies28.K28R044.datum178 hm0) ⟨8995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum179 (mem044 Elkies28.K28R044.datum179 hm1) ⟨8996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum180 (mem044 Elkies28.K28R044.datum180 hm2) ⟨8997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135151

namespace Row135152
local instance : Fact (Nat.Prime 93083) := ⟨Elkies28.K28R044.datum183.prime⟩
noncomputable def split : SplitData 93083 where
  t0 := Elkies28.K28R044.datum183.translatedRoot
  t1 := Elkies28.K28R044.datum184.translatedRoot
  t2 := Elkies28.K28R044.datum185.translatedRoot
  exponent := Elkies28.K28R044.datum183.exponent
  root0 := Elkies28.K28R044.datum183.root
  root1 := Elkies28.K28R044.datum184.root
  root2 := Elkies28.K28R044.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9000, by decide⟩ ⟨9001, by decide⟩ ⟨9002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135152) = [(9000, 2), (9001, 2), (9002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum183 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum184 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum185 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum183 (mem045 Elkies28.K28R044.datum183 hm0) ⟨9000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum184 (mem045 Elkies28.K28R044.datum184 hm1) ⟨9001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum185 (mem045 Elkies28.K28R044.datum185 hm2) ⟨9002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135152

namespace Row135153
local instance : Fact (Nat.Prime 93307) := ⟨Elkies28.K28R044.datum198.prime⟩
noncomputable def split : SplitData 93307 where
  t0 := Elkies28.K28R044.datum198.translatedRoot
  t1 := Elkies28.K28R044.datum199.translatedRoot
  t2 := Elkies28.K28R045.datum000.translatedRoot
  exponent := Elkies28.K28R044.datum198.exponent
  root0 := Elkies28.K28R044.datum198.root
  root1 := Elkies28.K28R044.datum199.root
  root2 := Elkies28.K28R045.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9015, by decide⟩ ⟨9016, by decide⟩ ⟨9017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135153) = [(9015, 2), (9016, 2), (9017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum198 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R044.datum199 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum000 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R044.datum198 (mem045 Elkies28.K28R044.datum198 hm0) ⟨9015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R044.datum199 (mem045 Elkies28.K28R044.datum199 hm1) ⟨9016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum000 (mem045 Elkies28.K28R045.datum000 hm2) ⟨9017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135153

namespace Row135154
local instance : Fact (Nat.Prime 93427) := ⟨Elkies28.K28R045.datum008.prime⟩
noncomputable def split : SplitData 93427 where
  t0 := Elkies28.K28R045.datum008.translatedRoot
  t1 := Elkies28.K28R045.datum009.translatedRoot
  t2 := Elkies28.K28R045.datum010.translatedRoot
  exponent := Elkies28.K28R045.datum008.exponent
  root0 := Elkies28.K28R045.datum008.root
  root1 := Elkies28.K28R045.datum009.root
  root2 := Elkies28.K28R045.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9025, by decide⟩ ⟨9026, by decide⟩ ⟨9027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135154) = [(9025, 2), (9026, 2), (9027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum008 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum009 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum010 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum008 (mem045 Elkies28.K28R045.datum008 hm0) ⟨9025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum009 (mem045 Elkies28.K28R045.datum009 hm1) ⟨9026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum010 (mem045 Elkies28.K28R045.datum010 hm2) ⟨9027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135154

namespace Row135155
local instance : Fact (Nat.Prime 93491) := ⟨Elkies28.K28R045.datum013.prime⟩
noncomputable def split : SplitData 93491 where
  t0 := Elkies28.K28R045.datum013.translatedRoot
  t1 := Elkies28.K28R045.datum014.translatedRoot
  t2 := Elkies28.K28R045.datum015.translatedRoot
  exponent := Elkies28.K28R045.datum013.exponent
  root0 := Elkies28.K28R045.datum013.root
  root1 := Elkies28.K28R045.datum014.root
  root2 := Elkies28.K28R045.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9030, by decide⟩ ⟨9031, by decide⟩ ⟨9032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135155) = [(9030, 2), (9031, 2), (9032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum013 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum014 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum015 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum013 (mem045 Elkies28.K28R045.datum013 hm0) ⟨9030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum014 (mem045 Elkies28.K28R045.datum014 hm1) ⟨9031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum015 (mem045 Elkies28.K28R045.datum015 hm2) ⟨9032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135155

namespace Row135156
local instance : Fact (Nat.Prime 93493) := ⟨Elkies28.K28R045.datum016.prime⟩
noncomputable def split : SplitData 93493 where
  t0 := Elkies28.K28R045.datum016.translatedRoot
  t1 := Elkies28.K28R045.datum017.translatedRoot
  t2 := Elkies28.K28R045.datum018.translatedRoot
  exponent := Elkies28.K28R045.datum016.exponent
  root0 := Elkies28.K28R045.datum016.root
  root1 := Elkies28.K28R045.datum017.root
  root2 := Elkies28.K28R045.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9033, by decide⟩ ⟨9034, by decide⟩ ⟨9035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135156) = [(9033, 2), (9034, 2), (9035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum016 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum017 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum018 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum016 (mem045 Elkies28.K28R045.datum016 hm0) ⟨9033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum017 (mem045 Elkies28.K28R045.datum017 hm1) ⟨9034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum018 (mem045 Elkies28.K28R045.datum018 hm2) ⟨9035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135156

namespace Row135157
local instance : Fact (Nat.Prime 93529) := ⟨Elkies28.K28R045.datum022.prime⟩
noncomputable def split : SplitData 93529 where
  t0 := Elkies28.K28R045.datum022.translatedRoot
  t1 := Elkies28.K28R045.datum023.translatedRoot
  t2 := Elkies28.K28R045.datum024.translatedRoot
  exponent := Elkies28.K28R045.datum022.exponent
  root0 := Elkies28.K28R045.datum022.root
  root1 := Elkies28.K28R045.datum023.root
  root2 := Elkies28.K28R045.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9039, by decide⟩ ⟨9040, by decide⟩ ⟨9041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135157) = [(9039, 2), (9040, 2), (9041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum022 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum023 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum024 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum022 (mem045 Elkies28.K28R045.datum022 hm0) ⟨9039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum023 (mem045 Elkies28.K28R045.datum023 hm1) ⟨9040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum024 (mem045 Elkies28.K28R045.datum024 hm2) ⟨9041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135157

namespace Row135158
local instance : Fact (Nat.Prime 93607) := ⟨Elkies28.K28R045.datum030.prime⟩
noncomputable def split : SplitData 93607 where
  t0 := Elkies28.K28R045.datum030.translatedRoot
  t1 := Elkies28.K28R045.datum031.translatedRoot
  t2 := Elkies28.K28R045.datum032.translatedRoot
  exponent := Elkies28.K28R045.datum030.exponent
  root0 := Elkies28.K28R045.datum030.root
  root1 := Elkies28.K28R045.datum031.root
  root2 := Elkies28.K28R045.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9047, by decide⟩ ⟨9048, by decide⟩ ⟨9049, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135158) = [(9047, 2), (9048, 2), (9049, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum030 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum031 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum032 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum030 (mem045 Elkies28.K28R045.datum030 hm0) ⟨9047, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum031 (mem045 Elkies28.K28R045.datum031 hm1) ⟨9048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum032 (mem045 Elkies28.K28R045.datum032 hm2) ⟨9049, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135158

namespace Row135159
local instance : Fact (Nat.Prime 93637) := ⟨Elkies28.K28R045.datum034.prime⟩
noncomputable def split : SplitData 93637 where
  t0 := Elkies28.K28R045.datum034.translatedRoot
  t1 := Elkies28.K28R045.datum035.translatedRoot
  t2 := Elkies28.K28R045.datum036.translatedRoot
  exponent := Elkies28.K28R045.datum034.exponent
  root0 := Elkies28.K28R045.datum034.root
  root1 := Elkies28.K28R045.datum035.root
  root2 := Elkies28.K28R045.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9051, by decide⟩ ⟨9052, by decide⟩ ⟨9053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135159) = [(9051, 2), (9052, 2), (9053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum034 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum035 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum036 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum034 (mem045 Elkies28.K28R045.datum034 hm0) ⟨9051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum035 (mem045 Elkies28.K28R045.datum035 hm1) ⟨9052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum036 (mem045 Elkies28.K28R045.datum036 hm2) ⟨9053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135159

namespace Row135160
local instance : Fact (Nat.Prime 93701) := ⟨Elkies28.K28R045.datum037.prime⟩
noncomputable def split : SplitData 93701 where
  t0 := Elkies28.K28R045.datum037.translatedRoot
  t1 := Elkies28.K28R045.datum038.translatedRoot
  t2 := Elkies28.K28R045.datum039.translatedRoot
  exponent := Elkies28.K28R045.datum037.exponent
  root0 := Elkies28.K28R045.datum037.root
  root1 := Elkies28.K28R045.datum038.root
  root2 := Elkies28.K28R045.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9054, by decide⟩ ⟨9055, by decide⟩ ⟨9056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135160) = [(9054, 2), (9055, 2), (9056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum037 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum038 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum039 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum037 (mem045 Elkies28.K28R045.datum037 hm0) ⟨9054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum038 (mem045 Elkies28.K28R045.datum038 hm1) ⟨9055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum039 (mem045 Elkies28.K28R045.datum039 hm2) ⟨9056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135160

namespace Row135161
local instance : Fact (Nat.Prime 93703) := ⟨Elkies28.K28R045.datum040.prime⟩
noncomputable def split : SplitData 93703 where
  t0 := Elkies28.K28R045.datum040.translatedRoot
  t1 := Elkies28.K28R045.datum041.translatedRoot
  t2 := Elkies28.K28R045.datum042.translatedRoot
  exponent := Elkies28.K28R045.datum040.exponent
  root0 := Elkies28.K28R045.datum040.root
  root1 := Elkies28.K28R045.datum041.root
  root2 := Elkies28.K28R045.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9057, by decide⟩ ⟨9058, by decide⟩ ⟨9059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135161) = [(9057, 2), (9058, 2), (9059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum040 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum041 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum042 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum040 (mem045 Elkies28.K28R045.datum040 hm0) ⟨9057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum041 (mem045 Elkies28.K28R045.datum041 hm1) ⟨9058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum042 (mem045 Elkies28.K28R045.datum042 hm2) ⟨9059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135161

namespace Row135162
local instance : Fact (Nat.Prime 93787) := ⟨Elkies28.K28R045.datum045.prime⟩
noncomputable def split : SplitData 93787 where
  t0 := Elkies28.K28R045.datum045.translatedRoot
  t1 := Elkies28.K28R045.datum046.translatedRoot
  t2 := Elkies28.K28R045.datum047.translatedRoot
  exponent := Elkies28.K28R045.datum045.exponent
  root0 := Elkies28.K28R045.datum045.root
  root1 := Elkies28.K28R045.datum046.root
  root2 := Elkies28.K28R045.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9062, by decide⟩ ⟨9063, by decide⟩ ⟨9064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135162) = [(9062, 2), (9063, 2), (9064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum045 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum046 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum047 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum045 (mem045 Elkies28.K28R045.datum045 hm0) ⟨9062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum046 (mem045 Elkies28.K28R045.datum046 hm1) ⟨9063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum047 (mem045 Elkies28.K28R045.datum047 hm2) ⟨9064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135162

namespace Row135163
local instance : Fact (Nat.Prime 93811) := ⟨Elkies28.K28R045.datum049.prime⟩
noncomputable def split : SplitData 93811 where
  t0 := Elkies28.K28R045.datum049.translatedRoot
  t1 := Elkies28.K28R045.datum050.translatedRoot
  t2 := Elkies28.K28R045.datum051.translatedRoot
  exponent := Elkies28.K28R045.datum049.exponent
  root0 := Elkies28.K28R045.datum049.root
  root1 := Elkies28.K28R045.datum050.root
  root2 := Elkies28.K28R045.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9066, by decide⟩ ⟨9067, by decide⟩ ⟨9068, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135163) = [(9066, 2), (9067, 2), (9068, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum049 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum050 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum051 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum049 (mem045 Elkies28.K28R045.datum049 hm0) ⟨9066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum050 (mem045 Elkies28.K28R045.datum050 hm1) ⟨9067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum051 (mem045 Elkies28.K28R045.datum051 hm2) ⟨9068, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135163

namespace Row135164
local instance : Fact (Nat.Prime 93967) := ⟨Elkies28.K28R045.datum061.prime⟩
noncomputable def split : SplitData 93967 where
  t0 := Elkies28.K28R045.datum061.translatedRoot
  t1 := Elkies28.K28R045.datum062.translatedRoot
  t2 := Elkies28.K28R045.datum063.translatedRoot
  exponent := Elkies28.K28R045.datum061.exponent
  root0 := Elkies28.K28R045.datum061.root
  root1 := Elkies28.K28R045.datum062.root
  root2 := Elkies28.K28R045.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9078, by decide⟩ ⟨9079, by decide⟩ ⟨9080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135164) = [(9078, 2), (9079, 2), (9080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum061 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum062 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum063 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum061 (mem045 Elkies28.K28R045.datum061 hm0) ⟨9078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum062 (mem045 Elkies28.K28R045.datum062 hm1) ⟨9079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum063 (mem045 Elkies28.K28R045.datum063 hm2) ⟨9080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135164

namespace Row135165
local instance : Fact (Nat.Prime 94109) := ⟨Elkies28.K28R045.datum073.prime⟩
noncomputable def split : SplitData 94109 where
  t0 := Elkies28.K28R045.datum073.translatedRoot
  t1 := Elkies28.K28R045.datum074.translatedRoot
  t2 := Elkies28.K28R045.datum075.translatedRoot
  exponent := Elkies28.K28R045.datum073.exponent
  root0 := Elkies28.K28R045.datum073.root
  root1 := Elkies28.K28R045.datum074.root
  root2 := Elkies28.K28R045.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9090, by decide⟩ ⟨9091, by decide⟩ ⟨9092, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135165) = [(9090, 2), (9091, 2), (9092, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum073 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum074 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum075 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum073 (mem045 Elkies28.K28R045.datum073 hm0) ⟨9090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum074 (mem045 Elkies28.K28R045.datum074 hm1) ⟨9091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum075 (mem045 Elkies28.K28R045.datum075 hm2) ⟨9092, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135165

namespace Row135166
local instance : Fact (Nat.Prime 94111) := ⟨Elkies28.K28R045.datum076.prime⟩
noncomputable def split : SplitData 94111 where
  t0 := Elkies28.K28R045.datum076.translatedRoot
  t1 := Elkies28.K28R045.datum077.translatedRoot
  t2 := Elkies28.K28R045.datum078.translatedRoot
  exponent := Elkies28.K28R045.datum076.exponent
  root0 := Elkies28.K28R045.datum076.root
  root1 := Elkies28.K28R045.datum077.root
  root2 := Elkies28.K28R045.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9093, by decide⟩ ⟨9094, by decide⟩ ⟨9095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135166) = [(9093, 2), (9094, 2), (9095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum076 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum077 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum078 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum076 (mem045 Elkies28.K28R045.datum076 hm0) ⟨9093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum077 (mem045 Elkies28.K28R045.datum077 hm1) ⟨9094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum078 (mem045 Elkies28.K28R045.datum078 hm2) ⟨9095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135166

namespace Row135167
local instance : Fact (Nat.Prime 94219) := ⟨Elkies28.K28R045.datum084.prime⟩
noncomputable def split : SplitData 94219 where
  t0 := Elkies28.K28R045.datum084.translatedRoot
  t1 := Elkies28.K28R045.datum085.translatedRoot
  t2 := Elkies28.K28R045.datum086.translatedRoot
  exponent := Elkies28.K28R045.datum084.exponent
  root0 := Elkies28.K28R045.datum084.root
  root1 := Elkies28.K28R045.datum085.root
  root2 := Elkies28.K28R045.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9101, by decide⟩ ⟨9102, by decide⟩ ⟨9103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135167) = [(9101, 2), (9102, 2), (9103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum084 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum085 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum086 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum084 (mem045 Elkies28.K28R045.datum084 hm0) ⟨9101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum085 (mem045 Elkies28.K28R045.datum085 hm1) ⟨9102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum086 (mem045 Elkies28.K28R045.datum086 hm2) ⟨9103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135167

namespace Row135168
local instance : Fact (Nat.Prime 94291) := ⟨Elkies28.K28R045.datum090.prime⟩
noncomputable def split : SplitData 94291 where
  t0 := Elkies28.K28R045.datum090.translatedRoot
  t1 := Elkies28.K28R045.datum091.translatedRoot
  t2 := Elkies28.K28R045.datum092.translatedRoot
  exponent := Elkies28.K28R045.datum090.exponent
  root0 := Elkies28.K28R045.datum090.root
  root1 := Elkies28.K28R045.datum091.root
  root2 := Elkies28.K28R045.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9107, by decide⟩ ⟨9108, by decide⟩ ⟨9109, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135168) = [(9107, 2), (9108, 2), (9109, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum090 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum091 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum092 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum090 (mem045 Elkies28.K28R045.datum090 hm0) ⟨9107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum091 (mem045 Elkies28.K28R045.datum091 hm1) ⟨9108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum092 (mem045 Elkies28.K28R045.datum092 hm2) ⟨9109, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135168

namespace Row135169
local instance : Fact (Nat.Prime 94307) := ⟨Elkies28.K28R045.datum093.prime⟩
noncomputable def split : SplitData 94307 where
  t0 := Elkies28.K28R045.datum093.translatedRoot
  t1 := Elkies28.K28R045.datum094.translatedRoot
  t2 := Elkies28.K28R045.datum095.translatedRoot
  exponent := Elkies28.K28R045.datum093.exponent
  root0 := Elkies28.K28R045.datum093.root
  root1 := Elkies28.K28R045.datum094.root
  root2 := Elkies28.K28R045.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9110, by decide⟩ ⟨9111, by decide⟩ ⟨9112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135169) = [(9110, 2), (9111, 2), (9112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum093 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum094 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum095 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum093 (mem045 Elkies28.K28R045.datum093 hm0) ⟨9110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum094 (mem045 Elkies28.K28R045.datum094 hm1) ⟨9111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum095 (mem045 Elkies28.K28R045.datum095 hm2) ⟨9112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135169

namespace Row135170
local instance : Fact (Nat.Prime 94331) := ⟨Elkies28.K28R045.datum098.prime⟩
noncomputable def split : SplitData 94331 where
  t0 := Elkies28.K28R045.datum098.translatedRoot
  t1 := Elkies28.K28R045.datum099.translatedRoot
  t2 := Elkies28.K28R045.datum100.translatedRoot
  exponent := Elkies28.K28R045.datum098.exponent
  root0 := Elkies28.K28R045.datum098.root
  root1 := Elkies28.K28R045.datum099.root
  root2 := Elkies28.K28R045.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9115, by decide⟩ ⟨9116, by decide⟩ ⟨9117, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135170) = [(9115, 2), (9116, 2), (9117, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum098 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum099 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum100 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum098 (mem045 Elkies28.K28R045.datum098 hm0) ⟨9115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum099 (mem045 Elkies28.K28R045.datum099 hm1) ⟨9116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum100 (mem045 Elkies28.K28R045.datum100 hm2) ⟨9117, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135170

namespace Row135171
local instance : Fact (Nat.Prime 94379) := ⟨Elkies28.K28R045.datum104.prime⟩
noncomputable def split : SplitData 94379 where
  t0 := Elkies28.K28R045.datum104.translatedRoot
  t1 := Elkies28.K28R045.datum105.translatedRoot
  t2 := Elkies28.K28R045.datum106.translatedRoot
  exponent := Elkies28.K28R045.datum104.exponent
  root0 := Elkies28.K28R045.datum104.root
  root1 := Elkies28.K28R045.datum105.root
  root2 := Elkies28.K28R045.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9121, by decide⟩ ⟨9122, by decide⟩ ⟨9123, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135171) = [(9121, 2), (9122, 2), (9123, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum104 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum105 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum106 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum104 (mem045 Elkies28.K28R045.datum104 hm0) ⟨9121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum105 (mem045 Elkies28.K28R045.datum105 hm1) ⟨9122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum106 (mem045 Elkies28.K28R045.datum106 hm2) ⟨9123, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135171

namespace Row135172
local instance : Fact (Nat.Prime 94397) := ⟨Elkies28.K28R045.datum107.prime⟩
noncomputable def split : SplitData 94397 where
  t0 := Elkies28.K28R045.datum107.translatedRoot
  t1 := Elkies28.K28R045.datum108.translatedRoot
  t2 := Elkies28.K28R045.datum109.translatedRoot
  exponent := Elkies28.K28R045.datum107.exponent
  root0 := Elkies28.K28R045.datum107.root
  root1 := Elkies28.K28R045.datum108.root
  root2 := Elkies28.K28R045.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9124, by decide⟩ ⟨9125, by decide⟩ ⟨9126, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135172) = [(9124, 2), (9125, 2), (9126, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum107 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum108 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum109 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum107 (mem045 Elkies28.K28R045.datum107 hm0) ⟨9124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum108 (mem045 Elkies28.K28R045.datum108 hm1) ⟨9125, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum109 (mem045 Elkies28.K28R045.datum109 hm2) ⟨9126, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135172

namespace Row135173
local instance : Fact (Nat.Prime 94441) := ⟨Elkies28.K28R045.datum114.prime⟩
noncomputable def split : SplitData 94441 where
  t0 := Elkies28.K28R045.datum114.translatedRoot
  t1 := Elkies28.K28R045.datum115.translatedRoot
  t2 := Elkies28.K28R045.datum116.translatedRoot
  exponent := Elkies28.K28R045.datum114.exponent
  root0 := Elkies28.K28R045.datum114.root
  root1 := Elkies28.K28R045.datum115.root
  root2 := Elkies28.K28R045.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9131, by decide⟩ ⟨9132, by decide⟩ ⟨9133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135173) = [(9131, 2), (9132, 2), (9133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum114 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum115 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum116 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum114 (mem045 Elkies28.K28R045.datum114 hm0) ⟨9131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum115 (mem045 Elkies28.K28R045.datum115 hm1) ⟨9132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum116 (mem045 Elkies28.K28R045.datum116 hm2) ⟨9133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135173

namespace Row135174
local instance : Fact (Nat.Prime 94513) := ⟨Elkies28.K28R045.datum120.prime⟩
noncomputable def split : SplitData 94513 where
  t0 := Elkies28.K28R045.datum120.translatedRoot
  t1 := Elkies28.K28R045.datum121.translatedRoot
  t2 := Elkies28.K28R045.datum122.translatedRoot
  exponent := Elkies28.K28R045.datum120.exponent
  root0 := Elkies28.K28R045.datum120.root
  root1 := Elkies28.K28R045.datum121.root
  root2 := Elkies28.K28R045.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9137, by decide⟩ ⟨9138, by decide⟩ ⟨9139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135174) = [(9137, 2), (9138, 2), (9139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum120 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum121 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum122 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum120 (mem045 Elkies28.K28R045.datum120 hm0) ⟨9137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum121 (mem045 Elkies28.K28R045.datum121 hm1) ⟨9138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum122 (mem045 Elkies28.K28R045.datum122 hm2) ⟨9139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135174

namespace Row135175
local instance : Fact (Nat.Prime 94529) := ⟨Elkies28.K28R045.datum123.prime⟩
noncomputable def split : SplitData 94529 where
  t0 := Elkies28.K28R045.datum123.translatedRoot
  t1 := Elkies28.K28R045.datum124.translatedRoot
  t2 := Elkies28.K28R045.datum125.translatedRoot
  exponent := Elkies28.K28R045.datum123.exponent
  root0 := Elkies28.K28R045.datum123.root
  root1 := Elkies28.K28R045.datum124.root
  root2 := Elkies28.K28R045.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9140, by decide⟩ ⟨9141, by decide⟩ ⟨9142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135175) = [(9140, 2), (9141, 2), (9142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum123 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum124 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum125 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum123 (mem045 Elkies28.K28R045.datum123 hm0) ⟨9140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum124 (mem045 Elkies28.K28R045.datum124 hm1) ⟨9141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum125 (mem045 Elkies28.K28R045.datum125 hm2) ⟨9142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135175

namespace Row135176
local instance : Fact (Nat.Prime 94531) := ⟨Elkies28.K28R045.datum126.prime⟩
noncomputable def split : SplitData 94531 where
  t0 := Elkies28.K28R045.datum126.translatedRoot
  t1 := Elkies28.K28R045.datum127.translatedRoot
  t2 := Elkies28.K28R045.datum128.translatedRoot
  exponent := Elkies28.K28R045.datum126.exponent
  root0 := Elkies28.K28R045.datum126.root
  root1 := Elkies28.K28R045.datum127.root
  root2 := Elkies28.K28R045.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9143, by decide⟩ ⟨9144, by decide⟩ ⟨9145, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135176) = [(9143, 2), (9144, 2), (9145, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum126 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum127 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum128 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum126 (mem045 Elkies28.K28R045.datum126 hm0) ⟨9143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum127 (mem045 Elkies28.K28R045.datum127 hm1) ⟨9144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum128 (mem045 Elkies28.K28R045.datum128 hm2) ⟨9145, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135176

namespace Row135177
local instance : Fact (Nat.Prime 94559) := ⟨Elkies28.K28R045.datum131.prime⟩
noncomputable def split : SplitData 94559 where
  t0 := Elkies28.K28R045.datum131.translatedRoot
  t1 := Elkies28.K28R045.datum132.translatedRoot
  t2 := Elkies28.K28R045.datum133.translatedRoot
  exponent := Elkies28.K28R045.datum131.exponent
  root0 := Elkies28.K28R045.datum131.root
  root1 := Elkies28.K28R045.datum132.root
  root2 := Elkies28.K28R045.datum133.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9148, by decide⟩ ⟨9149, by decide⟩ ⟨9150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135177) = [(9148, 2), (9149, 2), (9150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum131 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum132 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum133 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum131 (mem045 Elkies28.K28R045.datum131 hm0) ⟨9148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum132 (mem045 Elkies28.K28R045.datum132 hm1) ⟨9149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum133 (mem045 Elkies28.K28R045.datum133 hm2) ⟨9150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135177

namespace Row135178
local instance : Fact (Nat.Prime 94597) := ⟨Elkies28.K28R045.datum135.prime⟩
noncomputable def split : SplitData 94597 where
  t0 := Elkies28.K28R045.datum135.translatedRoot
  t1 := Elkies28.K28R045.datum136.translatedRoot
  t2 := Elkies28.K28R045.datum137.translatedRoot
  exponent := Elkies28.K28R045.datum135.exponent
  root0 := Elkies28.K28R045.datum135.root
  root1 := Elkies28.K28R045.datum136.root
  root2 := Elkies28.K28R045.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9152, by decide⟩ ⟨9153, by decide⟩ ⟨9154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135178) = [(9152, 2), (9153, 2), (9154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum135 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum136 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum137 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum135 (mem045 Elkies28.K28R045.datum135 hm0) ⟨9152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum136 (mem045 Elkies28.K28R045.datum136 hm1) ⟨9153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum137 (mem045 Elkies28.K28R045.datum137 hm2) ⟨9154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135178

namespace Row135179
local instance : Fact (Nat.Prime 94811) := ⟨Elkies28.K28R045.datum147.prime⟩
noncomputable def split : SplitData 94811 where
  t0 := Elkies28.K28R045.datum147.translatedRoot
  t1 := Elkies28.K28R045.datum148.translatedRoot
  t2 := Elkies28.K28R045.datum149.translatedRoot
  exponent := Elkies28.K28R045.datum147.exponent
  root0 := Elkies28.K28R045.datum147.root
  root1 := Elkies28.K28R045.datum148.root
  root2 := Elkies28.K28R045.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9164, by decide⟩ ⟨9165, by decide⟩ ⟨9166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135179) = [(9164, 2), (9165, 2), (9166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum147 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum148 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum149 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum147 (mem045 Elkies28.K28R045.datum147 hm0) ⟨9164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum148 (mem045 Elkies28.K28R045.datum148 hm1) ⟨9165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum149 (mem045 Elkies28.K28R045.datum149 hm2) ⟨9166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135179

namespace Row135180
local instance : Fact (Nat.Prime 94837) := ⟨Elkies28.K28R045.datum152.prime⟩
noncomputable def split : SplitData 94837 where
  t0 := Elkies28.K28R045.datum152.translatedRoot
  t1 := Elkies28.K28R045.datum153.translatedRoot
  t2 := Elkies28.K28R045.datum154.translatedRoot
  exponent := Elkies28.K28R045.datum152.exponent
  root0 := Elkies28.K28R045.datum152.root
  root1 := Elkies28.K28R045.datum153.root
  root2 := Elkies28.K28R045.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9169, by decide⟩ ⟨9170, by decide⟩ ⟨9171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135180) = [(9169, 2), (9170, 2), (9171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum152 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum153 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum154 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum152 (mem045 Elkies28.K28R045.datum152 hm0) ⟨9169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum153 (mem045 Elkies28.K28R045.datum153 hm1) ⟨9170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum154 (mem045 Elkies28.K28R045.datum154 hm2) ⟨9171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135180

namespace Row135181
local instance : Fact (Nat.Prime 94841) := ⟨Elkies28.K28R045.datum155.prime⟩
noncomputable def split : SplitData 94841 where
  t0 := Elkies28.K28R045.datum155.translatedRoot
  t1 := Elkies28.K28R045.datum156.translatedRoot
  t2 := Elkies28.K28R045.datum157.translatedRoot
  exponent := Elkies28.K28R045.datum155.exponent
  root0 := Elkies28.K28R045.datum155.root
  root1 := Elkies28.K28R045.datum156.root
  root2 := Elkies28.K28R045.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9172, by decide⟩ ⟨9173, by decide⟩ ⟨9174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135181) = [(9172, 2), (9173, 2), (9174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum155 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum156 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum157 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum155 (mem045 Elkies28.K28R045.datum155 hm0) ⟨9172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum156 (mem045 Elkies28.K28R045.datum156 hm1) ⟨9173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum157 (mem045 Elkies28.K28R045.datum157 hm2) ⟨9174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135181

namespace Row135182
local instance : Fact (Nat.Prime 94847) := ⟨Elkies28.K28R045.datum158.prime⟩
noncomputable def split : SplitData 94847 where
  t0 := Elkies28.K28R045.datum158.translatedRoot
  t1 := Elkies28.K28R045.datum159.translatedRoot
  t2 := Elkies28.K28R045.datum160.translatedRoot
  exponent := Elkies28.K28R045.datum158.exponent
  root0 := Elkies28.K28R045.datum158.root
  root1 := Elkies28.K28R045.datum159.root
  root2 := Elkies28.K28R045.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9175, by decide⟩ ⟨9176, by decide⟩ ⟨9177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135182) = [(9175, 2), (9176, 2), (9177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum158 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum159 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum160 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum158 (mem045 Elkies28.K28R045.datum158 hm0) ⟨9175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum159 (mem045 Elkies28.K28R045.datum159 hm1) ⟨9176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum160 (mem045 Elkies28.K28R045.datum160 hm2) ⟨9177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135182

namespace Row135183
local instance : Fact (Nat.Prime 94999) := ⟨Elkies28.K28R045.datum166.prime⟩
noncomputable def split : SplitData 94999 where
  t0 := Elkies28.K28R045.datum166.translatedRoot
  t1 := Elkies28.K28R045.datum167.translatedRoot
  t2 := Elkies28.K28R045.datum168.translatedRoot
  exponent := Elkies28.K28R045.datum166.exponent
  root0 := Elkies28.K28R045.datum166.root
  root1 := Elkies28.K28R045.datum167.root
  root2 := Elkies28.K28R045.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9183, by decide⟩ ⟨9184, by decide⟩ ⟨9185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135183) = [(9183, 2), (9184, 2), (9185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum166 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum167 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum168 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum166 (mem045 Elkies28.K28R045.datum166 hm0) ⟨9183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum167 (mem045 Elkies28.K28R045.datum167 hm1) ⟨9184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum168 (mem045 Elkies28.K28R045.datum168 hm2) ⟨9185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135183

namespace Row135184
local instance : Fact (Nat.Prime 95009) := ⟨Elkies28.K28R045.datum170.prime⟩
noncomputable def split : SplitData 95009 where
  t0 := Elkies28.K28R045.datum170.translatedRoot
  t1 := Elkies28.K28R045.datum171.translatedRoot
  t2 := Elkies28.K28R045.datum172.translatedRoot
  exponent := Elkies28.K28R045.datum170.exponent
  root0 := Elkies28.K28R045.datum170.root
  root1 := Elkies28.K28R045.datum171.root
  root2 := Elkies28.K28R045.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9187, by decide⟩ ⟨9188, by decide⟩ ⟨9189, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135184) = [(9187, 2), (9188, 2), (9189, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum170 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum171 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum172 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum170 (mem045 Elkies28.K28R045.datum170 hm0) ⟨9187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum171 (mem045 Elkies28.K28R045.datum171 hm1) ⟨9188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum172 (mem045 Elkies28.K28R045.datum172 hm2) ⟨9189, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135184

namespace Row135185
local instance : Fact (Nat.Prime 95063) := ⟨Elkies28.K28R045.datum175.prime⟩
noncomputable def split : SplitData 95063 where
  t0 := Elkies28.K28R045.datum175.translatedRoot
  t1 := Elkies28.K28R045.datum176.translatedRoot
  t2 := Elkies28.K28R045.datum177.translatedRoot
  exponent := Elkies28.K28R045.datum175.exponent
  root0 := Elkies28.K28R045.datum175.root
  root1 := Elkies28.K28R045.datum176.root
  root2 := Elkies28.K28R045.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9192, by decide⟩ ⟨9193, by decide⟩ ⟨9194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135185) = [(9192, 2), (9193, 2), (9194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum175 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum176 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum177 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum175 (mem045 Elkies28.K28R045.datum175 hm0) ⟨9192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum176 (mem045 Elkies28.K28R045.datum176 hm1) ⟨9193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum177 (mem045 Elkies28.K28R045.datum177 hm2) ⟨9194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135185

namespace Row135186
local instance : Fact (Nat.Prime 95107) := ⟨Elkies28.K28R045.datum180.prime⟩
noncomputable def split : SplitData 95107 where
  t0 := Elkies28.K28R045.datum180.translatedRoot
  t1 := Elkies28.K28R045.datum181.translatedRoot
  t2 := Elkies28.K28R045.datum182.translatedRoot
  exponent := Elkies28.K28R045.datum180.exponent
  root0 := Elkies28.K28R045.datum180.root
  root1 := Elkies28.K28R045.datum181.root
  root2 := Elkies28.K28R045.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9197, by decide⟩ ⟨9198, by decide⟩ ⟨9199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135186) = [(9197, 2), (9198, 2), (9199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum180 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum181 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum182 ∈ Elkies28.K28C045.rawData := by simp [Elkies28.K28C045.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum180 (mem045 Elkies28.K28R045.datum180 hm0) ⟨9197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum181 (mem045 Elkies28.K28R045.datum181 hm1) ⟨9198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum182 (mem045 Elkies28.K28R045.datum182 hm2) ⟨9199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135186

namespace Row135187
local instance : Fact (Nat.Prime 95273) := ⟨Elkies28.K28R045.datum191.prime⟩
noncomputable def split : SplitData 95273 where
  t0 := Elkies28.K28R045.datum191.translatedRoot
  t1 := Elkies28.K28R045.datum192.translatedRoot
  t2 := Elkies28.K28R045.datum193.translatedRoot
  exponent := Elkies28.K28R045.datum191.exponent
  root0 := Elkies28.K28R045.datum191.root
  root1 := Elkies28.K28R045.datum192.root
  root2 := Elkies28.K28R045.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9208, by decide⟩ ⟨9209, by decide⟩ ⟨9210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135187) = [(9208, 2), (9209, 2), (9210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum191 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum192 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum193 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum191 (mem046 Elkies28.K28R045.datum191 hm0) ⟨9208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum192 (mem046 Elkies28.K28R045.datum192 hm1) ⟨9209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum193 (mem046 Elkies28.K28R045.datum193 hm2) ⟨9210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135187

namespace Row135188
local instance : Fact (Nat.Prime 95287) := ⟨Elkies28.K28R045.datum195.prime⟩
noncomputable def split : SplitData 95287 where
  t0 := Elkies28.K28R045.datum195.translatedRoot
  t1 := Elkies28.K28R045.datum196.translatedRoot
  t2 := Elkies28.K28R045.datum197.translatedRoot
  exponent := Elkies28.K28R045.datum195.exponent
  root0 := Elkies28.K28R045.datum195.root
  root1 := Elkies28.K28R045.datum196.root
  root2 := Elkies28.K28R045.datum197.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9212, by decide⟩ ⟨9213, by decide⟩ ⟨9214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135188) = [(9212, 2), (9213, 2), (9214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum195 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum196 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum197 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum195 (mem046 Elkies28.K28R045.datum195 hm0) ⟨9212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum196 (mem046 Elkies28.K28R045.datum196 hm1) ⟨9213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R045.datum197 (mem046 Elkies28.K28R045.datum197 hm2) ⟨9214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135188

namespace Row135189
local instance : Fact (Nat.Prime 95317) := ⟨Elkies28.K28R045.datum199.prime⟩
noncomputable def split : SplitData 95317 where
  t0 := Elkies28.K28R045.datum199.translatedRoot
  t1 := Elkies28.K28R046.datum000.translatedRoot
  t2 := Elkies28.K28R046.datum001.translatedRoot
  exponent := Elkies28.K28R045.datum199.exponent
  root0 := Elkies28.K28R045.datum199.root
  root1 := Elkies28.K28R046.datum000.root
  root2 := Elkies28.K28R046.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9216, by decide⟩ ⟨9217, by decide⟩ ⟨9218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135189) = [(9216, 2), (9217, 2), (9218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R045.datum199 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum000 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum001 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R045.datum199 (mem046 Elkies28.K28R045.datum199 hm0) ⟨9216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum000 (mem046 Elkies28.K28R046.datum000 hm1) ⟨9217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum001 (mem046 Elkies28.K28R046.datum001 hm2) ⟨9218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135189

namespace Row135190
local instance : Fact (Nat.Prime 95339) := ⟨Elkies28.K28R046.datum002.prime⟩
noncomputable def split : SplitData 95339 where
  t0 := Elkies28.K28R046.datum002.translatedRoot
  t1 := Elkies28.K28R046.datum003.translatedRoot
  t2 := Elkies28.K28R046.datum004.translatedRoot
  exponent := Elkies28.K28R046.datum002.exponent
  root0 := Elkies28.K28R046.datum002.root
  root1 := Elkies28.K28R046.datum003.root
  root2 := Elkies28.K28R046.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9219, by decide⟩ ⟨9220, by decide⟩ ⟨9221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135190) = [(9219, 2), (9220, 2), (9221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum002 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum003 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum004 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum002 (mem046 Elkies28.K28R046.datum002 hm0) ⟨9219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum003 (mem046 Elkies28.K28R046.datum003 hm1) ⟨9220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum004 (mem046 Elkies28.K28R046.datum004 hm2) ⟨9221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135190

namespace Row135191
local instance : Fact (Nat.Prime 95419) := ⟨Elkies28.K28R046.datum007.prime⟩
noncomputable def split : SplitData 95419 where
  t0 := Elkies28.K28R046.datum007.translatedRoot
  t1 := Elkies28.K28R046.datum008.translatedRoot
  t2 := Elkies28.K28R046.datum009.translatedRoot
  exponent := Elkies28.K28R046.datum007.exponent
  root0 := Elkies28.K28R046.datum007.root
  root1 := Elkies28.K28R046.datum008.root
  root2 := Elkies28.K28R046.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9224, by decide⟩ ⟨9225, by decide⟩ ⟨9226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135191) = [(9224, 2), (9225, 2), (9226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum007 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum008 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum009 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum007 (mem046 Elkies28.K28R046.datum007 hm0) ⟨9224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum008 (mem046 Elkies28.K28R046.datum008 hm1) ⟨9225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum009 (mem046 Elkies28.K28R046.datum009 hm2) ⟨9226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135191

namespace Row135192
local instance : Fact (Nat.Prime 95783) := ⟨Elkies28.K28R046.datum032.prime⟩
noncomputable def split : SplitData 95783 where
  t0 := Elkies28.K28R046.datum032.translatedRoot
  t1 := Elkies28.K28R046.datum033.translatedRoot
  t2 := Elkies28.K28R046.datum034.translatedRoot
  exponent := Elkies28.K28R046.datum032.exponent
  root0 := Elkies28.K28R046.datum032.root
  root1 := Elkies28.K28R046.datum033.root
  root2 := Elkies28.K28R046.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9249, by decide⟩ ⟨9250, by decide⟩ ⟨9251, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135192) = [(9249, 2), (9250, 2), (9251, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum032 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum033 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum034 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum032 (mem046 Elkies28.K28R046.datum032 hm0) ⟨9249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum033 (mem046 Elkies28.K28R046.datum033 hm1) ⟨9250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum034 (mem046 Elkies28.K28R046.datum034 hm2) ⟨9251, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135192

namespace Row135193
local instance : Fact (Nat.Prime 95801) := ⟨Elkies28.K28R046.datum035.prime⟩
noncomputable def split : SplitData 95801 where
  t0 := Elkies28.K28R046.datum035.translatedRoot
  t1 := Elkies28.K28R046.datum036.translatedRoot
  t2 := Elkies28.K28R046.datum037.translatedRoot
  exponent := Elkies28.K28R046.datum035.exponent
  root0 := Elkies28.K28R046.datum035.root
  root1 := Elkies28.K28R046.datum036.root
  root2 := Elkies28.K28R046.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9252, by decide⟩ ⟨9253, by decide⟩ ⟨9254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135193) = [(9252, 2), (9253, 2), (9254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum035 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum036 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum037 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum035 (mem046 Elkies28.K28R046.datum035 hm0) ⟨9252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum036 (mem046 Elkies28.K28R046.datum036 hm1) ⟨9253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum037 (mem046 Elkies28.K28R046.datum037 hm2) ⟨9254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135193

namespace Row135194
local instance : Fact (Nat.Prime 95873) := ⟨Elkies28.K28R046.datum041.prime⟩
noncomputable def split : SplitData 95873 where
  t0 := Elkies28.K28R046.datum041.translatedRoot
  t1 := Elkies28.K28R046.datum042.translatedRoot
  t2 := Elkies28.K28R046.datum043.translatedRoot
  exponent := Elkies28.K28R046.datum041.exponent
  root0 := Elkies28.K28R046.datum041.root
  root1 := Elkies28.K28R046.datum042.root
  root2 := Elkies28.K28R046.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9258, by decide⟩ ⟨9259, by decide⟩ ⟨9260, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135194) = [(9258, 2), (9259, 2), (9260, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum041 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum042 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum043 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum041 (mem046 Elkies28.K28R046.datum041 hm0) ⟨9258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum042 (mem046 Elkies28.K28R046.datum042 hm1) ⟨9259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum043 (mem046 Elkies28.K28R046.datum043 hm2) ⟨9260, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135194

namespace Row135195
local instance : Fact (Nat.Prime 95881) := ⟨Elkies28.K28R046.datum044.prime⟩
noncomputable def split : SplitData 95881 where
  t0 := Elkies28.K28R046.datum044.translatedRoot
  t1 := Elkies28.K28R046.datum045.translatedRoot
  t2 := Elkies28.K28R046.datum046.translatedRoot
  exponent := Elkies28.K28R046.datum044.exponent
  root0 := Elkies28.K28R046.datum044.root
  root1 := Elkies28.K28R046.datum045.root
  root2 := Elkies28.K28R046.datum046.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9261, by decide⟩ ⟨9262, by decide⟩ ⟨9263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135195) = [(9261, 2), (9262, 2), (9263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum044 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum045 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum046 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum044 (mem046 Elkies28.K28R046.datum044 hm0) ⟨9261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum045 (mem046 Elkies28.K28R046.datum045 hm1) ⟨9262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum046 (mem046 Elkies28.K28R046.datum046 hm2) ⟨9263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135195

namespace Row135196
local instance : Fact (Nat.Prime 95929) := ⟨Elkies28.K28R046.datum049.prime⟩
noncomputable def split : SplitData 95929 where
  t0 := Elkies28.K28R046.datum049.translatedRoot
  t1 := Elkies28.K28R046.datum050.translatedRoot
  t2 := Elkies28.K28R046.datum051.translatedRoot
  exponent := Elkies28.K28R046.datum049.exponent
  root0 := Elkies28.K28R046.datum049.root
  root1 := Elkies28.K28R046.datum050.root
  root2 := Elkies28.K28R046.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9266, by decide⟩ ⟨9267, by decide⟩ ⟨9268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135196) = [(9266, 2), (9267, 2), (9268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum049 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum050 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum051 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum049 (mem046 Elkies28.K28R046.datum049 hm0) ⟨9266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum050 (mem046 Elkies28.K28R046.datum050 hm1) ⟨9267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum051 (mem046 Elkies28.K28R046.datum051 hm2) ⟨9268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135196

namespace Row135197
local instance : Fact (Nat.Prime 95989) := ⟨Elkies28.K28R046.datum054.prime⟩
noncomputable def split : SplitData 95989 where
  t0 := Elkies28.K28R046.datum054.translatedRoot
  t1 := Elkies28.K28R046.datum055.translatedRoot
  t2 := Elkies28.K28R046.datum056.translatedRoot
  exponent := Elkies28.K28R046.datum054.exponent
  root0 := Elkies28.K28R046.datum054.root
  root1 := Elkies28.K28R046.datum055.root
  root2 := Elkies28.K28R046.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9271, by decide⟩ ⟨9272, by decide⟩ ⟨9273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135197) = [(9271, 2), (9272, 2), (9273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum054 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum055 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum056 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum054 (mem046 Elkies28.K28R046.datum054 hm0) ⟨9271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum055 (mem046 Elkies28.K28R046.datum055 hm1) ⟨9272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum056 (mem046 Elkies28.K28R046.datum056 hm2) ⟨9273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135197

namespace Row135198
local instance : Fact (Nat.Prime 96461) := ⟨Elkies28.K28R046.datum079.prime⟩
noncomputable def split : SplitData 96461 where
  t0 := Elkies28.K28R046.datum079.translatedRoot
  t1 := Elkies28.K28R046.datum080.translatedRoot
  t2 := Elkies28.K28R046.datum081.translatedRoot
  exponent := Elkies28.K28R046.datum079.exponent
  root0 := Elkies28.K28R046.datum079.root
  root1 := Elkies28.K28R046.datum080.root
  root2 := Elkies28.K28R046.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9296, by decide⟩ ⟨9297, by decide⟩ ⟨9298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135198) = [(9296, 2), (9297, 2), (9298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum079 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum080 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum081 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum079 (mem046 Elkies28.K28R046.datum079 hm0) ⟨9296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum080 (mem046 Elkies28.K28R046.datum080 hm1) ⟨9297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum081 (mem046 Elkies28.K28R046.datum081 hm2) ⟨9298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135198

namespace Row135199
local instance : Fact (Nat.Prime 96799) := ⟨Elkies28.K28R046.datum103.prime⟩
noncomputable def split : SplitData 96799 where
  t0 := Elkies28.K28R046.datum103.translatedRoot
  t1 := Elkies28.K28R046.datum104.translatedRoot
  t2 := Elkies28.K28R046.datum105.translatedRoot
  exponent := Elkies28.K28R046.datum103.exponent
  root0 := Elkies28.K28R046.datum103.root
  root1 := Elkies28.K28R046.datum104.root
  root2 := Elkies28.K28R046.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9320, by decide⟩ ⟨9321, by decide⟩ ⟨9322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135199) = [(9320, 2), (9321, 2), (9322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum103 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum104 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum105 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum103 (mem046 Elkies28.K28R046.datum103 hm0) ⟨9320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum104 (mem046 Elkies28.K28R046.datum104 hm1) ⟨9321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum105 (mem046 Elkies28.K28R046.datum105 hm2) ⟨9322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135199

namespace Row135200
local instance : Fact (Nat.Prime 96827) := ⟨Elkies28.K28R046.datum108.prime⟩
noncomputable def split : SplitData 96827 where
  t0 := Elkies28.K28R046.datum108.translatedRoot
  t1 := Elkies28.K28R046.datum109.translatedRoot
  t2 := Elkies28.K28R046.datum110.translatedRoot
  exponent := Elkies28.K28R046.datum108.exponent
  root0 := Elkies28.K28R046.datum108.root
  root1 := Elkies28.K28R046.datum109.root
  root2 := Elkies28.K28R046.datum110.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9325, by decide⟩ ⟨9326, by decide⟩ ⟨9327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135200) = [(9325, 2), (9326, 2), (9327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum108 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum109 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum110 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum108 (mem046 Elkies28.K28R046.datum108 hm0) ⟨9325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum109 (mem046 Elkies28.K28R046.datum109 hm1) ⟨9326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum110 (mem046 Elkies28.K28R046.datum110 hm2) ⟨9327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135200

namespace Row135201
local instance : Fact (Nat.Prime 96857) := ⟨Elkies28.K28R046.datum112.prime⟩
noncomputable def split : SplitData 96857 where
  t0 := Elkies28.K28R046.datum112.translatedRoot
  t1 := Elkies28.K28R046.datum113.translatedRoot
  t2 := Elkies28.K28R046.datum114.translatedRoot
  exponent := Elkies28.K28R046.datum112.exponent
  root0 := Elkies28.K28R046.datum112.root
  root1 := Elkies28.K28R046.datum113.root
  root2 := Elkies28.K28R046.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9329, by decide⟩ ⟨9330, by decide⟩ ⟨9331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135201) = [(9329, 2), (9330, 2), (9331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum112 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum113 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum114 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum112 (mem046 Elkies28.K28R046.datum112 hm0) ⟨9329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum113 (mem046 Elkies28.K28R046.datum113 hm1) ⟨9330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum114 (mem046 Elkies28.K28R046.datum114 hm2) ⟨9331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135201

namespace Row135202
local instance : Fact (Nat.Prime 97001) := ⟨Elkies28.K28R046.datum120.prime⟩
noncomputable def split : SplitData 97001 where
  t0 := Elkies28.K28R046.datum120.translatedRoot
  t1 := Elkies28.K28R046.datum121.translatedRoot
  t2 := Elkies28.K28R046.datum122.translatedRoot
  exponent := Elkies28.K28R046.datum120.exponent
  root0 := Elkies28.K28R046.datum120.root
  root1 := Elkies28.K28R046.datum121.root
  root2 := Elkies28.K28R046.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9337, by decide⟩ ⟨9338, by decide⟩ ⟨9339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135202) = [(9337, 2), (9338, 2), (9339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum120 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum121 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum122 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum120 (mem046 Elkies28.K28R046.datum120 hm0) ⟨9337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum121 (mem046 Elkies28.K28R046.datum121 hm1) ⟨9338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum122 (mem046 Elkies28.K28R046.datum122 hm2) ⟨9339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135202

namespace Row135203
local instance : Fact (Nat.Prime 97171) := ⟨Elkies28.K28R046.datum130.prime⟩
noncomputable def split : SplitData 97171 where
  t0 := Elkies28.K28R046.datum130.translatedRoot
  t1 := Elkies28.K28R046.datum131.translatedRoot
  t2 := Elkies28.K28R046.datum132.translatedRoot
  exponent := Elkies28.K28R046.datum130.exponent
  root0 := Elkies28.K28R046.datum130.root
  root1 := Elkies28.K28R046.datum131.root
  root2 := Elkies28.K28R046.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9347, by decide⟩ ⟨9348, by decide⟩ ⟨9349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135203) = [(9347, 2), (9348, 2), (9349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum130 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum131 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum132 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum130 (mem046 Elkies28.K28R046.datum130 hm0) ⟨9347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum131 (mem046 Elkies28.K28R046.datum131 hm1) ⟨9348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum132 (mem046 Elkies28.K28R046.datum132 hm2) ⟨9349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135203

namespace Row135204
local instance : Fact (Nat.Prime 97177) := ⟨Elkies28.K28R046.datum133.prime⟩
noncomputable def split : SplitData 97177 where
  t0 := Elkies28.K28R046.datum133.translatedRoot
  t1 := Elkies28.K28R046.datum134.translatedRoot
  t2 := Elkies28.K28R046.datum135.translatedRoot
  exponent := Elkies28.K28R046.datum133.exponent
  root0 := Elkies28.K28R046.datum133.root
  root1 := Elkies28.K28R046.datum134.root
  root2 := Elkies28.K28R046.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9350, by decide⟩ ⟨9351, by decide⟩ ⟨9352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135204) = [(9350, 2), (9351, 2), (9352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum133 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum134 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum135 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum133 (mem046 Elkies28.K28R046.datum133 hm0) ⟨9350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum134 (mem046 Elkies28.K28R046.datum134 hm1) ⟨9351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum135 (mem046 Elkies28.K28R046.datum135 hm2) ⟨9352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135204

namespace Row135205
local instance : Fact (Nat.Prime 97453) := ⟨Elkies28.K28R046.datum144.prime⟩
noncomputable def split : SplitData 97453 where
  t0 := Elkies28.K28R046.datum144.translatedRoot
  t1 := Elkies28.K28R046.datum145.translatedRoot
  t2 := Elkies28.K28R046.datum146.translatedRoot
  exponent := Elkies28.K28R046.datum144.exponent
  root0 := Elkies28.K28R046.datum144.root
  root1 := Elkies28.K28R046.datum145.root
  root2 := Elkies28.K28R046.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9361, by decide⟩ ⟨9362, by decide⟩ ⟨9363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135205) = [(9361, 2), (9362, 2), (9363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum144 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum145 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum146 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum144 (mem046 Elkies28.K28R046.datum144 hm0) ⟨9361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum145 (mem046 Elkies28.K28R046.datum145 hm1) ⟨9362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum146 (mem046 Elkies28.K28R046.datum146 hm2) ⟨9363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135205

namespace Row135206
local instance : Fact (Nat.Prime 97579) := ⟨Elkies28.K28R046.datum153.prime⟩
noncomputable def split : SplitData 97579 where
  t0 := Elkies28.K28R046.datum153.translatedRoot
  t1 := Elkies28.K28R046.datum154.translatedRoot
  t2 := Elkies28.K28R046.datum155.translatedRoot
  exponent := Elkies28.K28R046.datum153.exponent
  root0 := Elkies28.K28R046.datum153.root
  root1 := Elkies28.K28R046.datum154.root
  root2 := Elkies28.K28R046.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9370, by decide⟩ ⟨9371, by decide⟩ ⟨9372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135206) = [(9370, 2), (9371, 2), (9372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum153 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum154 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum155 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum153 (mem046 Elkies28.K28R046.datum153 hm0) ⟨9370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum154 (mem046 Elkies28.K28R046.datum154 hm1) ⟨9371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum155 (mem046 Elkies28.K28R046.datum155 hm2) ⟨9372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135206

namespace Row135207
local instance : Fact (Nat.Prime 97729) := ⟨Elkies28.K28R046.datum162.prime⟩
noncomputable def split : SplitData 97729 where
  t0 := Elkies28.K28R046.datum162.translatedRoot
  t1 := Elkies28.K28R046.datum163.translatedRoot
  t2 := Elkies28.K28R046.datum164.translatedRoot
  exponent := Elkies28.K28R046.datum162.exponent
  root0 := Elkies28.K28R046.datum162.root
  root1 := Elkies28.K28R046.datum163.root
  root2 := Elkies28.K28R046.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9379, by decide⟩ ⟨9380, by decide⟩ ⟨9381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135207) = [(9379, 2), (9380, 2), (9381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum162 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum163 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum164 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum162 (mem046 Elkies28.K28R046.datum162 hm0) ⟨9379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum163 (mem046 Elkies28.K28R046.datum163 hm1) ⟨9380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum164 (mem046 Elkies28.K28R046.datum164 hm2) ⟨9381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135207

namespace Row135208
local instance : Fact (Nat.Prime 97789) := ⟨Elkies28.K28R046.datum168.prime⟩
noncomputable def split : SplitData 97789 where
  t0 := Elkies28.K28R046.datum168.translatedRoot
  t1 := Elkies28.K28R046.datum169.translatedRoot
  t2 := Elkies28.K28R046.datum170.translatedRoot
  exponent := Elkies28.K28R046.datum168.exponent
  root0 := Elkies28.K28R046.datum168.root
  root1 := Elkies28.K28R046.datum169.root
  root2 := Elkies28.K28R046.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9385, by decide⟩ ⟨9386, by decide⟩ ⟨9387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135208) = [(9385, 2), (9386, 2), (9387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum168 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum169 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum170 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum168 (mem046 Elkies28.K28R046.datum168 hm0) ⟨9385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum169 (mem046 Elkies28.K28R046.datum169 hm1) ⟨9386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum170 (mem046 Elkies28.K28R046.datum170 hm2) ⟨9387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135208

namespace Row135209
local instance : Fact (Nat.Prime 97813) := ⟨Elkies28.K28R046.datum171.prime⟩
noncomputable def split : SplitData 97813 where
  t0 := Elkies28.K28R046.datum171.translatedRoot
  t1 := Elkies28.K28R046.datum172.translatedRoot
  t2 := Elkies28.K28R046.datum173.translatedRoot
  exponent := Elkies28.K28R046.datum171.exponent
  root0 := Elkies28.K28R046.datum171.root
  root1 := Elkies28.K28R046.datum172.root
  root2 := Elkies28.K28R046.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9388, by decide⟩ ⟨9389, by decide⟩ ⟨9390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135209) = [(9388, 2), (9389, 2), (9390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum171 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum172 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum173 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum171 (mem046 Elkies28.K28R046.datum171 hm0) ⟨9388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum172 (mem046 Elkies28.K28R046.datum172 hm1) ⟨9389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum173 (mem046 Elkies28.K28R046.datum173 hm2) ⟨9390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135209

namespace Row135210
local instance : Fact (Nat.Prime 97829) := ⟨Elkies28.K28R046.datum174.prime⟩
noncomputable def split : SplitData 97829 where
  t0 := Elkies28.K28R046.datum174.translatedRoot
  t1 := Elkies28.K28R046.datum175.translatedRoot
  t2 := Elkies28.K28R046.datum176.translatedRoot
  exponent := Elkies28.K28R046.datum174.exponent
  root0 := Elkies28.K28R046.datum174.root
  root1 := Elkies28.K28R046.datum175.root
  root2 := Elkies28.K28R046.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9391, by decide⟩ ⟨9392, by decide⟩ ⟨9393, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135210) = [(9391, 2), (9392, 2), (9393, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum174 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum175 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum176 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum174 (mem046 Elkies28.K28R046.datum174 hm0) ⟨9391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum175 (mem046 Elkies28.K28R046.datum175 hm1) ⟨9392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum176 (mem046 Elkies28.K28R046.datum176 hm2) ⟨9393, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135210

namespace Row135211
local instance : Fact (Nat.Prime 97843) := ⟨Elkies28.K28R046.datum178.prime⟩
noncomputable def split : SplitData 97843 where
  t0 := Elkies28.K28R046.datum178.translatedRoot
  t1 := Elkies28.K28R046.datum179.translatedRoot
  t2 := Elkies28.K28R046.datum180.translatedRoot
  exponent := Elkies28.K28R046.datum178.exponent
  root0 := Elkies28.K28R046.datum178.root
  root1 := Elkies28.K28R046.datum179.root
  root2 := Elkies28.K28R046.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9395, by decide⟩ ⟨9396, by decide⟩ ⟨9397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135211) = [(9395, 2), (9396, 2), (9397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum178 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum179 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum180 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum178 (mem046 Elkies28.K28R046.datum178 hm0) ⟨9395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum179 (mem046 Elkies28.K28R046.datum179 hm1) ⟨9396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum180 (mem046 Elkies28.K28R046.datum180 hm2) ⟨9397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135211

namespace Row135212
local instance : Fact (Nat.Prime 97861) := ⟨Elkies28.K28R046.datum182.prime⟩
noncomputable def split : SplitData 97861 where
  t0 := Elkies28.K28R046.datum182.translatedRoot
  t1 := Elkies28.K28R046.datum183.translatedRoot
  t2 := Elkies28.K28R046.datum184.translatedRoot
  exponent := Elkies28.K28R046.datum182.exponent
  root0 := Elkies28.K28R046.datum182.root
  root1 := Elkies28.K28R046.datum183.root
  root2 := Elkies28.K28R046.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9399, by decide⟩ ⟨9400, by decide⟩ ⟨9401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135212) = [(9399, 2), (9400, 2), (9401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum182 ∈ Elkies28.K28C046.rawData := by simp [Elkies28.K28C046.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum183 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum184 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum182 (mem046 Elkies28.K28R046.datum182 hm0) ⟨9399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum183 (mem047 Elkies28.K28R046.datum183 hm1) ⟨9400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum184 (mem047 Elkies28.K28R046.datum184 hm2) ⟨9401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135212

namespace Row135213
local instance : Fact (Nat.Prime 97967) := ⟨Elkies28.K28R046.datum191.prime⟩
noncomputable def split : SplitData 97967 where
  t0 := Elkies28.K28R046.datum191.translatedRoot
  t1 := Elkies28.K28R046.datum192.translatedRoot
  t2 := Elkies28.K28R046.datum193.translatedRoot
  exponent := Elkies28.K28R046.datum191.exponent
  root0 := Elkies28.K28R046.datum191.root
  root1 := Elkies28.K28R046.datum192.root
  root2 := Elkies28.K28R046.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9408, by decide⟩ ⟨9409, by decide⟩ ⟨9410, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135213) = [(9408, 2), (9409, 2), (9410, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum191 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum192 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum193 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum191 (mem047 Elkies28.K28R046.datum191 hm0) ⟨9408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum192 (mem047 Elkies28.K28R046.datum192 hm1) ⟨9409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R046.datum193 (mem047 Elkies28.K28R046.datum193 hm2) ⟨9410, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135213

namespace Row135214
local instance : Fact (Nat.Prime 98143) := ⟨Elkies28.K28R046.datum199.prime⟩
noncomputable def split : SplitData 98143 where
  t0 := Elkies28.K28R046.datum199.translatedRoot
  t1 := Elkies28.K28R047.datum000.translatedRoot
  t2 := Elkies28.K28R047.datum001.translatedRoot
  exponent := Elkies28.K28R046.datum199.exponent
  root0 := Elkies28.K28R046.datum199.root
  root1 := Elkies28.K28R047.datum000.root
  root2 := Elkies28.K28R047.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9416, by decide⟩ ⟨9417, by decide⟩ ⟨9418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135214) = [(9416, 2), (9417, 2), (9418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R046.datum199 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum000 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum001 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R046.datum199 (mem047 Elkies28.K28R046.datum199 hm0) ⟨9416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum000 (mem047 Elkies28.K28R047.datum000 hm1) ⟨9417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum001 (mem047 Elkies28.K28R047.datum001 hm2) ⟨9418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135214

namespace Row135215
local instance : Fact (Nat.Prime 98257) := ⟨Elkies28.K28R047.datum005.prime⟩
noncomputable def split : SplitData 98257 where
  t0 := Elkies28.K28R047.datum005.translatedRoot
  t1 := Elkies28.K28R047.datum006.translatedRoot
  t2 := Elkies28.K28R047.datum007.translatedRoot
  exponent := Elkies28.K28R047.datum005.exponent
  root0 := Elkies28.K28R047.datum005.root
  root1 := Elkies28.K28R047.datum006.root
  root2 := Elkies28.K28R047.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9422, by decide⟩ ⟨9423, by decide⟩ ⟨9424, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135215) = [(9422, 2), (9423, 2), (9424, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum005 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum006 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum007 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum005 (mem047 Elkies28.K28R047.datum005 hm0) ⟨9422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum006 (mem047 Elkies28.K28R047.datum006 hm1) ⟨9423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum007 (mem047 Elkies28.K28R047.datum007 hm2) ⟨9424, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135215

namespace Row135216
local instance : Fact (Nat.Prime 98321) := ⟨Elkies28.K28R047.datum011.prime⟩
noncomputable def split : SplitData 98321 where
  t0 := Elkies28.K28R047.datum011.translatedRoot
  t1 := Elkies28.K28R047.datum012.translatedRoot
  t2 := Elkies28.K28R047.datum013.translatedRoot
  exponent := Elkies28.K28R047.datum011.exponent
  root0 := Elkies28.K28R047.datum011.root
  root1 := Elkies28.K28R047.datum012.root
  root2 := Elkies28.K28R047.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9428, by decide⟩ ⟨9429, by decide⟩ ⟨9430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135216) = [(9428, 2), (9429, 2), (9430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum011 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum012 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum013 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum011 (mem047 Elkies28.K28R047.datum011 hm0) ⟨9428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum012 (mem047 Elkies28.K28R047.datum012 hm1) ⟨9429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum013 (mem047 Elkies28.K28R047.datum013 hm2) ⟨9430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135216

namespace Row135217
local instance : Fact (Nat.Prime 98347) := ⟨Elkies28.K28R047.datum015.prime⟩
noncomputable def split : SplitData 98347 where
  t0 := Elkies28.K28R047.datum015.translatedRoot
  t1 := Elkies28.K28R047.datum016.translatedRoot
  t2 := Elkies28.K28R047.datum017.translatedRoot
  exponent := Elkies28.K28R047.datum015.exponent
  root0 := Elkies28.K28R047.datum015.root
  root1 := Elkies28.K28R047.datum016.root
  root2 := Elkies28.K28R047.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9432, by decide⟩ ⟨9433, by decide⟩ ⟨9434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135217) = [(9432, 2), (9433, 2), (9434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum015 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum016 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum017 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum015 (mem047 Elkies28.K28R047.datum015 hm0) ⟨9432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum016 (mem047 Elkies28.K28R047.datum016 hm1) ⟨9433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum017 (mem047 Elkies28.K28R047.datum017 hm2) ⟨9434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135217

namespace Row135218
local instance : Fact (Nat.Prime 98429) := ⟨Elkies28.K28R047.datum024.prime⟩
noncomputable def split : SplitData 98429 where
  t0 := Elkies28.K28R047.datum024.translatedRoot
  t1 := Elkies28.K28R047.datum025.translatedRoot
  t2 := Elkies28.K28R047.datum026.translatedRoot
  exponent := Elkies28.K28R047.datum024.exponent
  root0 := Elkies28.K28R047.datum024.root
  root1 := Elkies28.K28R047.datum025.root
  root2 := Elkies28.K28R047.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9441, by decide⟩ ⟨9442, by decide⟩ ⟨9443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135218) = [(9441, 2), (9442, 2), (9443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum024 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum025 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum026 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum024 (mem047 Elkies28.K28R047.datum024 hm0) ⟨9441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum025 (mem047 Elkies28.K28R047.datum025 hm1) ⟨9442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum026 (mem047 Elkies28.K28R047.datum026 hm2) ⟨9443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135218

namespace Row135219
local instance : Fact (Nat.Prime 98543) := ⟨Elkies28.K28R047.datum035.prime⟩
noncomputable def split : SplitData 98543 where
  t0 := Elkies28.K28R047.datum035.translatedRoot
  t1 := Elkies28.K28R047.datum036.translatedRoot
  t2 := Elkies28.K28R047.datum037.translatedRoot
  exponent := Elkies28.K28R047.datum035.exponent
  root0 := Elkies28.K28R047.datum035.root
  root1 := Elkies28.K28R047.datum036.root
  root2 := Elkies28.K28R047.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9452, by decide⟩ ⟨9453, by decide⟩ ⟨9454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135219) = [(9452, 2), (9453, 2), (9454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum035 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum036 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum037 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum035 (mem047 Elkies28.K28R047.datum035 hm0) ⟨9452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum036 (mem047 Elkies28.K28R047.datum036 hm1) ⟨9453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum037 (mem047 Elkies28.K28R047.datum037 hm2) ⟨9454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135219

namespace Row135220
local instance : Fact (Nat.Prime 98597) := ⟨Elkies28.K28R047.datum040.prime⟩
noncomputable def split : SplitData 98597 where
  t0 := Elkies28.K28R047.datum040.translatedRoot
  t1 := Elkies28.K28R047.datum041.translatedRoot
  t2 := Elkies28.K28R047.datum042.translatedRoot
  exponent := Elkies28.K28R047.datum040.exponent
  root0 := Elkies28.K28R047.datum040.root
  root1 := Elkies28.K28R047.datum041.root
  root2 := Elkies28.K28R047.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9457, by decide⟩ ⟨9458, by decide⟩ ⟨9459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135220) = [(9457, 2), (9458, 2), (9459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum040 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum041 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum042 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum040 (mem047 Elkies28.K28R047.datum040 hm0) ⟨9457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum041 (mem047 Elkies28.K28R047.datum041 hm1) ⟨9458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum042 (mem047 Elkies28.K28R047.datum042 hm2) ⟨9459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135220

namespace Row135221
local instance : Fact (Nat.Prime 98639) := ⟨Elkies28.K28R047.datum045.prime⟩
noncomputable def split : SplitData 98639 where
  t0 := Elkies28.K28R047.datum045.translatedRoot
  t1 := Elkies28.K28R047.datum046.translatedRoot
  t2 := Elkies28.K28R047.datum047.translatedRoot
  exponent := Elkies28.K28R047.datum045.exponent
  root0 := Elkies28.K28R047.datum045.root
  root1 := Elkies28.K28R047.datum046.root
  root2 := Elkies28.K28R047.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9462, by decide⟩ ⟨9463, by decide⟩ ⟨9464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135221) = [(9462, 2), (9463, 2), (9464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum045 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum046 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum047 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum045 (mem047 Elkies28.K28R047.datum045 hm0) ⟨9462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum046 (mem047 Elkies28.K28R047.datum046 hm1) ⟨9463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum047 (mem047 Elkies28.K28R047.datum047 hm2) ⟨9464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135221

namespace Row135222
local instance : Fact (Nat.Prime 98717) := ⟨Elkies28.K28R047.datum052.prime⟩
noncomputable def split : SplitData 98717 where
  t0 := Elkies28.K28R047.datum052.translatedRoot
  t1 := Elkies28.K28R047.datum053.translatedRoot
  t2 := Elkies28.K28R047.datum054.translatedRoot
  exponent := Elkies28.K28R047.datum052.exponent
  root0 := Elkies28.K28R047.datum052.root
  root1 := Elkies28.K28R047.datum053.root
  root2 := Elkies28.K28R047.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9469, by decide⟩ ⟨9470, by decide⟩ ⟨9471, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135222) = [(9469, 2), (9470, 2), (9471, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum052 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum053 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum054 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum052 (mem047 Elkies28.K28R047.datum052 hm0) ⟨9469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum053 (mem047 Elkies28.K28R047.datum053 hm1) ⟨9470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum054 (mem047 Elkies28.K28R047.datum054 hm2) ⟨9471, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135222

namespace Row135223
local instance : Fact (Nat.Prime 98779) := ⟨Elkies28.K28R047.datum057.prime⟩
noncomputable def split : SplitData 98779 where
  t0 := Elkies28.K28R047.datum057.translatedRoot
  t1 := Elkies28.K28R047.datum058.translatedRoot
  t2 := Elkies28.K28R047.datum059.translatedRoot
  exponent := Elkies28.K28R047.datum057.exponent
  root0 := Elkies28.K28R047.datum057.root
  root1 := Elkies28.K28R047.datum058.root
  root2 := Elkies28.K28R047.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9474, by decide⟩ ⟨9475, by decide⟩ ⟨9476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135223) = [(9474, 2), (9475, 2), (9476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum057 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum058 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum059 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum057 (mem047 Elkies28.K28R047.datum057 hm0) ⟨9474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum058 (mem047 Elkies28.K28R047.datum058 hm1) ⟨9475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum059 (mem047 Elkies28.K28R047.datum059 hm2) ⟨9476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135223

namespace Row135224
local instance : Fact (Nat.Prime 98869) := ⟨Elkies28.K28R047.datum065.prime⟩
noncomputable def split : SplitData 98869 where
  t0 := Elkies28.K28R047.datum065.translatedRoot
  t1 := Elkies28.K28R047.datum066.translatedRoot
  t2 := Elkies28.K28R047.datum067.translatedRoot
  exponent := Elkies28.K28R047.datum065.exponent
  root0 := Elkies28.K28R047.datum065.root
  root1 := Elkies28.K28R047.datum066.root
  root2 := Elkies28.K28R047.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9482, by decide⟩ ⟨9483, by decide⟩ ⟨9484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135224) = [(9482, 2), (9483, 2), (9484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum065 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum066 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum067 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum065 (mem047 Elkies28.K28R047.datum065 hm0) ⟨9482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum066 (mem047 Elkies28.K28R047.datum066 hm1) ⟨9483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum067 (mem047 Elkies28.K28R047.datum067 hm2) ⟨9484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135224

namespace Row135225
local instance : Fact (Nat.Prime 98899) := ⟨Elkies28.K28R047.datum070.prime⟩
noncomputable def split : SplitData 98899 where
  t0 := Elkies28.K28R047.datum070.translatedRoot
  t1 := Elkies28.K28R047.datum071.translatedRoot
  t2 := Elkies28.K28R047.datum072.translatedRoot
  exponent := Elkies28.K28R047.datum070.exponent
  root0 := Elkies28.K28R047.datum070.root
  root1 := Elkies28.K28R047.datum071.root
  root2 := Elkies28.K28R047.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9487, by decide⟩ ⟨9488, by decide⟩ ⟨9489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135225) = [(9487, 2), (9488, 2), (9489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum070 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum071 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum072 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum070 (mem047 Elkies28.K28R047.datum070 hm0) ⟨9487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum071 (mem047 Elkies28.K28R047.datum071 hm1) ⟨9488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum072 (mem047 Elkies28.K28R047.datum072 hm2) ⟨9489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135225

namespace Row135226
local instance : Fact (Nat.Prime 98953) := ⟨Elkies28.K28R047.datum078.prime⟩
noncomputable def split : SplitData 98953 where
  t0 := Elkies28.K28R047.datum078.translatedRoot
  t1 := Elkies28.K28R047.datum079.translatedRoot
  t2 := Elkies28.K28R047.datum080.translatedRoot
  exponent := Elkies28.K28R047.datum078.exponent
  root0 := Elkies28.K28R047.datum078.root
  root1 := Elkies28.K28R047.datum079.root
  root2 := Elkies28.K28R047.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9495, by decide⟩ ⟨9496, by decide⟩ ⟨9497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135226) = [(9495, 2), (9496, 2), (9497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum078 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum079 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum080 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum078 (mem047 Elkies28.K28R047.datum078 hm0) ⟨9495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum079 (mem047 Elkies28.K28R047.datum079 hm1) ⟨9496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum080 (mem047 Elkies28.K28R047.datum080 hm2) ⟨9497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135226

namespace Row135227
local instance : Fact (Nat.Prime 98981) := ⟨Elkies28.K28R047.datum081.prime⟩
noncomputable def split : SplitData 98981 where
  t0 := Elkies28.K28R047.datum081.translatedRoot
  t1 := Elkies28.K28R047.datum082.translatedRoot
  t2 := Elkies28.K28R047.datum083.translatedRoot
  exponent := Elkies28.K28R047.datum081.exponent
  root0 := Elkies28.K28R047.datum081.root
  root1 := Elkies28.K28R047.datum082.root
  root2 := Elkies28.K28R047.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9498, by decide⟩ ⟨9499, by decide⟩ ⟨9500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135227) = [(9498, 2), (9499, 2), (9500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum081 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum082 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum083 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum081 (mem047 Elkies28.K28R047.datum081 hm0) ⟨9498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum082 (mem047 Elkies28.K28R047.datum082 hm1) ⟨9499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum083 (mem047 Elkies28.K28R047.datum083 hm2) ⟨9500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135227

namespace Row135228
local instance : Fact (Nat.Prime 99079) := ⟨Elkies28.K28R047.datum090.prime⟩
noncomputable def split : SplitData 99079 where
  t0 := Elkies28.K28R047.datum090.translatedRoot
  t1 := Elkies28.K28R047.datum091.translatedRoot
  t2 := Elkies28.K28R047.datum092.translatedRoot
  exponent := Elkies28.K28R047.datum090.exponent
  root0 := Elkies28.K28R047.datum090.root
  root1 := Elkies28.K28R047.datum091.root
  root2 := Elkies28.K28R047.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9507, by decide⟩ ⟨9508, by decide⟩ ⟨9509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135228) = [(9507, 2), (9508, 2), (9509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum090 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum091 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum092 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum090 (mem047 Elkies28.K28R047.datum090 hm0) ⟨9507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum091 (mem047 Elkies28.K28R047.datum091 hm1) ⟨9508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum092 (mem047 Elkies28.K28R047.datum092 hm2) ⟨9509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135228

namespace Row135229
local instance : Fact (Nat.Prime 99391) := ⟨Elkies28.K28R047.datum106.prime⟩
noncomputable def split : SplitData 99391 where
  t0 := Elkies28.K28R047.datum106.translatedRoot
  t1 := Elkies28.K28R047.datum107.translatedRoot
  t2 := Elkies28.K28R047.datum108.translatedRoot
  exponent := Elkies28.K28R047.datum106.exponent
  root0 := Elkies28.K28R047.datum106.root
  root1 := Elkies28.K28R047.datum107.root
  root2 := Elkies28.K28R047.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9523, by decide⟩ ⟨9524, by decide⟩ ⟨9525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135229) = [(9523, 2), (9524, 2), (9525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum106 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum107 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum108 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum106 (mem047 Elkies28.K28R047.datum106 hm0) ⟨9523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum107 (mem047 Elkies28.K28R047.datum107 hm1) ⟨9524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum108 (mem047 Elkies28.K28R047.datum108 hm2) ⟨9525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135229

namespace Row135230
local instance : Fact (Nat.Prime 99469) := ⟨Elkies28.K28R047.datum114.prime⟩
noncomputable def split : SplitData 99469 where
  t0 := Elkies28.K28R047.datum114.translatedRoot
  t1 := Elkies28.K28R047.datum115.translatedRoot
  t2 := Elkies28.K28R047.datum116.translatedRoot
  exponent := Elkies28.K28R047.datum114.exponent
  root0 := Elkies28.K28R047.datum114.root
  root1 := Elkies28.K28R047.datum115.root
  root2 := Elkies28.K28R047.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9531, by decide⟩ ⟨9532, by decide⟩ ⟨9533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135230) = [(9531, 2), (9532, 2), (9533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum114 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum115 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum116 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum114 (mem047 Elkies28.K28R047.datum114 hm0) ⟨9531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum115 (mem047 Elkies28.K28R047.datum115 hm1) ⟨9532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum116 (mem047 Elkies28.K28R047.datum116 hm2) ⟨9533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135230

namespace Row135231
local instance : Fact (Nat.Prime 99529) := ⟨Elkies28.K28R047.datum119.prime⟩
noncomputable def split : SplitData 99529 where
  t0 := Elkies28.K28R047.datum119.translatedRoot
  t1 := Elkies28.K28R047.datum120.translatedRoot
  t2 := Elkies28.K28R047.datum121.translatedRoot
  exponent := Elkies28.K28R047.datum119.exponent
  root0 := Elkies28.K28R047.datum119.root
  root1 := Elkies28.K28R047.datum120.root
  root2 := Elkies28.K28R047.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9536, by decide⟩ ⟨9537, by decide⟩ ⟨9538, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135231) = [(9536, 2), (9537, 2), (9538, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum119 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum120 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum121 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum119 (mem047 Elkies28.K28R047.datum119 hm0) ⟨9536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum120 (mem047 Elkies28.K28R047.datum120 hm1) ⟨9537, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum121 (mem047 Elkies28.K28R047.datum121 hm2) ⟨9538, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135231

namespace Row135232
local instance : Fact (Nat.Prime 99559) := ⟨Elkies28.K28R047.datum123.prime⟩
noncomputable def split : SplitData 99559 where
  t0 := Elkies28.K28R047.datum123.translatedRoot
  t1 := Elkies28.K28R047.datum124.translatedRoot
  t2 := Elkies28.K28R047.datum125.translatedRoot
  exponent := Elkies28.K28R047.datum123.exponent
  root0 := Elkies28.K28R047.datum123.root
  root1 := Elkies28.K28R047.datum124.root
  root2 := Elkies28.K28R047.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9540, by decide⟩ ⟨9541, by decide⟩ ⟨9542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135232) = [(9540, 2), (9541, 2), (9542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum123 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum124 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum125 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum123 (mem047 Elkies28.K28R047.datum123 hm0) ⟨9540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum124 (mem047 Elkies28.K28R047.datum124 hm1) ⟨9541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum125 (mem047 Elkies28.K28R047.datum125 hm2) ⟨9542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135232

namespace Row135233
local instance : Fact (Nat.Prime 99563) := ⟨Elkies28.K28R047.datum126.prime⟩
noncomputable def split : SplitData 99563 where
  t0 := Elkies28.K28R047.datum126.translatedRoot
  t1 := Elkies28.K28R047.datum127.translatedRoot
  t2 := Elkies28.K28R047.datum128.translatedRoot
  exponent := Elkies28.K28R047.datum126.exponent
  root0 := Elkies28.K28R047.datum126.root
  root1 := Elkies28.K28R047.datum127.root
  root2 := Elkies28.K28R047.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9543, by decide⟩ ⟨9544, by decide⟩ ⟨9545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135233) = [(9543, 2), (9544, 2), (9545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum126 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum127 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum128 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum126 (mem047 Elkies28.K28R047.datum126 hm0) ⟨9543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum127 (mem047 Elkies28.K28R047.datum127 hm1) ⟨9544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum128 (mem047 Elkies28.K28R047.datum128 hm2) ⟨9545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135233

namespace Row135234
local instance : Fact (Nat.Prime 99713) := ⟨Elkies28.K28R047.datum136.prime⟩
noncomputable def split : SplitData 99713 where
  t0 := Elkies28.K28R047.datum136.translatedRoot
  t1 := Elkies28.K28R047.datum137.translatedRoot
  t2 := Elkies28.K28R047.datum138.translatedRoot
  exponent := Elkies28.K28R047.datum136.exponent
  root0 := Elkies28.K28R047.datum136.root
  root1 := Elkies28.K28R047.datum137.root
  root2 := Elkies28.K28R047.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9553, by decide⟩ ⟨9554, by decide⟩ ⟨9555, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135234) = [(9553, 2), (9554, 2), (9555, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum136 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum137 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum138 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum136 (mem047 Elkies28.K28R047.datum136 hm0) ⟨9553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum137 (mem047 Elkies28.K28R047.datum137 hm1) ⟨9554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum138 (mem047 Elkies28.K28R047.datum138 hm2) ⟨9555, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135234

namespace Row135235
local instance : Fact (Nat.Prime 99817) := ⟨Elkies28.K28R047.datum142.prime⟩
noncomputable def split : SplitData 99817 where
  t0 := Elkies28.K28R047.datum142.translatedRoot
  t1 := Elkies28.K28R047.datum143.translatedRoot
  t2 := Elkies28.K28R047.datum144.translatedRoot
  exponent := Elkies28.K28R047.datum142.exponent
  root0 := Elkies28.K28R047.datum142.root
  root1 := Elkies28.K28R047.datum143.root
  root2 := Elkies28.K28R047.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9559, by decide⟩ ⟨9560, by decide⟩ ⟨9561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135235) = [(9559, 2), (9560, 2), (9561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum142 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum143 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum144 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum142 (mem047 Elkies28.K28R047.datum142 hm0) ⟨9559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum143 (mem047 Elkies28.K28R047.datum143 hm1) ⟨9560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum144 (mem047 Elkies28.K28R047.datum144 hm2) ⟨9561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135235

namespace Row135236
local instance : Fact (Nat.Prime 99829) := ⟨Elkies28.K28R047.datum146.prime⟩
noncomputable def split : SplitData 99829 where
  t0 := Elkies28.K28R047.datum146.translatedRoot
  t1 := Elkies28.K28R047.datum147.translatedRoot
  t2 := Elkies28.K28R047.datum148.translatedRoot
  exponent := Elkies28.K28R047.datum146.exponent
  root0 := Elkies28.K28R047.datum146.root
  root1 := Elkies28.K28R047.datum147.root
  root2 := Elkies28.K28R047.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9563, by decide⟩ ⟨9564, by decide⟩ ⟨9565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135236) = [(9563, 2), (9564, 2), (9565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum146 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum147 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum148 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum146 (mem047 Elkies28.K28R047.datum146 hm0) ⟨9563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum147 (mem047 Elkies28.K28R047.datum147 hm1) ⟨9564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum148 (mem047 Elkies28.K28R047.datum148 hm2) ⟨9565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135236

namespace Row135237
local instance : Fact (Nat.Prime 99971) := ⟨Elkies28.K28R047.datum158.prime⟩
noncomputable def split : SplitData 99971 where
  t0 := Elkies28.K28R047.datum158.translatedRoot
  t1 := Elkies28.K28R047.datum159.translatedRoot
  t2 := Elkies28.K28R047.datum160.translatedRoot
  exponent := Elkies28.K28R047.datum158.exponent
  root0 := Elkies28.K28R047.datum158.root
  root1 := Elkies28.K28R047.datum159.root
  root2 := Elkies28.K28R047.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9575, by decide⟩ ⟨9576, by decide⟩ ⟨9577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135237) = [(9575, 2), (9576, 2), (9577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum158 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum159 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum160 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum158 (mem047 Elkies28.K28R047.datum158 hm0) ⟨9575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum159 (mem047 Elkies28.K28R047.datum159 hm1) ⟨9576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum160 (mem047 Elkies28.K28R047.datum160 hm2) ⟨9577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135237

namespace Row135238
local instance : Fact (Nat.Prime 100043) := ⟨Elkies28.K28R047.datum163.prime⟩
noncomputable def split : SplitData 100043 where
  t0 := Elkies28.K28R047.datum163.translatedRoot
  t1 := Elkies28.K28R047.datum164.translatedRoot
  t2 := Elkies28.K28R047.datum165.translatedRoot
  exponent := Elkies28.K28R047.datum163.exponent
  root0 := Elkies28.K28R047.datum163.root
  root1 := Elkies28.K28R047.datum164.root
  root2 := Elkies28.K28R047.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9580, by decide⟩ ⟨9581, by decide⟩ ⟨9582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135238) = [(9580, 2), (9581, 2), (9582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum163 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum164 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum165 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum163 (mem047 Elkies28.K28R047.datum163 hm0) ⟨9580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum164 (mem047 Elkies28.K28R047.datum164 hm1) ⟨9581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum165 (mem047 Elkies28.K28R047.datum165 hm2) ⟨9582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135238

namespace Row135239
local instance : Fact (Nat.Prime 100057) := ⟨Elkies28.K28R047.datum167.prime⟩
noncomputable def split : SplitData 100057 where
  t0 := Elkies28.K28R047.datum167.translatedRoot
  t1 := Elkies28.K28R047.datum168.translatedRoot
  t2 := Elkies28.K28R047.datum169.translatedRoot
  exponent := Elkies28.K28R047.datum167.exponent
  root0 := Elkies28.K28R047.datum167.root
  root1 := Elkies28.K28R047.datum168.root
  root2 := Elkies28.K28R047.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9584, by decide⟩ ⟨9585, by decide⟩ ⟨9586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135239) = [(9584, 2), (9585, 2), (9586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum167 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum168 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum169 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum167 (mem047 Elkies28.K28R047.datum167 hm0) ⟨9584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum168 (mem047 Elkies28.K28R047.datum168 hm1) ⟨9585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum169 (mem047 Elkies28.K28R047.datum169 hm2) ⟨9586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135239

namespace Row135240
local instance : Fact (Nat.Prime 100183) := ⟨Elkies28.K28R047.datum175.prime⟩
noncomputable def split : SplitData 100183 where
  t0 := Elkies28.K28R047.datum175.translatedRoot
  t1 := Elkies28.K28R047.datum176.translatedRoot
  t2 := Elkies28.K28R047.datum177.translatedRoot
  exponent := Elkies28.K28R047.datum175.exponent
  root0 := Elkies28.K28R047.datum175.root
  root1 := Elkies28.K28R047.datum176.root
  root2 := Elkies28.K28R047.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9592, by decide⟩ ⟨9593, by decide⟩ ⟨9594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135240) = [(9592, 2), (9593, 2), (9594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum175 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum176 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum177 ∈ Elkies28.K28C047.rawData := by simp [Elkies28.K28C047.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum175 (mem047 Elkies28.K28R047.datum175 hm0) ⟨9592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum176 (mem047 Elkies28.K28R047.datum176 hm1) ⟨9593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum177 (mem047 Elkies28.K28R047.datum177 hm2) ⟨9594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135240

namespace Row135241
local instance : Fact (Nat.Prime 100403) := ⟨Elkies28.K28R047.datum191.prime⟩
noncomputable def split : SplitData 100403 where
  t0 := Elkies28.K28R047.datum191.translatedRoot
  t1 := Elkies28.K28R047.datum192.translatedRoot
  t2 := Elkies28.K28R047.datum193.translatedRoot
  exponent := Elkies28.K28R047.datum191.exponent
  root0 := Elkies28.K28R047.datum191.root
  root1 := Elkies28.K28R047.datum192.root
  root2 := Elkies28.K28R047.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9608, by decide⟩ ⟨9609, by decide⟩ ⟨9610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135241) = [(9608, 2), (9609, 2), (9610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum191 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum192 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum193 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum191 (mem048 Elkies28.K28R047.datum191 hm0) ⟨9608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum192 (mem048 Elkies28.K28R047.datum192 hm1) ⟨9609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R047.datum193 (mem048 Elkies28.K28R047.datum193 hm2) ⟨9610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135241

namespace Row135242
local instance : Fact (Nat.Prime 100519) := ⟨Elkies28.K28R047.datum199.prime⟩
noncomputable def split : SplitData 100519 where
  t0 := Elkies28.K28R047.datum199.translatedRoot
  t1 := Elkies28.K28R048.datum000.translatedRoot
  t2 := Elkies28.K28R048.datum001.translatedRoot
  exponent := Elkies28.K28R047.datum199.exponent
  root0 := Elkies28.K28R047.datum199.root
  root1 := Elkies28.K28R048.datum000.root
  root2 := Elkies28.K28R048.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9616, by decide⟩ ⟨9617, by decide⟩ ⟨9618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135242) = [(9616, 2), (9617, 2), (9618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R047.datum199 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum000 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum001 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R047.datum199 (mem048 Elkies28.K28R047.datum199 hm0) ⟨9616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum000 (mem048 Elkies28.K28R048.datum000 hm1) ⟨9617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum001 (mem048 Elkies28.K28R048.datum001 hm2) ⟨9618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135242

namespace Row135243
local instance : Fact (Nat.Prime 100741) := ⟨Elkies28.K28R048.datum009.prime⟩
noncomputable def split : SplitData 100741 where
  t0 := Elkies28.K28R048.datum009.translatedRoot
  t1 := Elkies28.K28R048.datum010.translatedRoot
  t2 := Elkies28.K28R048.datum011.translatedRoot
  exponent := Elkies28.K28R048.datum009.exponent
  root0 := Elkies28.K28R048.datum009.root
  root1 := Elkies28.K28R048.datum010.root
  root2 := Elkies28.K28R048.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9626, by decide⟩ ⟨9627, by decide⟩ ⟨9628, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135243) = [(9626, 2), (9627, 2), (9628, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum009 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum010 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum011 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum009 (mem048 Elkies28.K28R048.datum009 hm0) ⟨9626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum010 (mem048 Elkies28.K28R048.datum010 hm1) ⟨9627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum011 (mem048 Elkies28.K28R048.datum011 hm2) ⟨9628, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135243

namespace Row135244
local instance : Fact (Nat.Prime 100799) := ⟨Elkies28.K28R048.datum012.prime⟩
noncomputable def split : SplitData 100799 where
  t0 := Elkies28.K28R048.datum012.translatedRoot
  t1 := Elkies28.K28R048.datum013.translatedRoot
  t2 := Elkies28.K28R048.datum014.translatedRoot
  exponent := Elkies28.K28R048.datum012.exponent
  root0 := Elkies28.K28R048.datum012.root
  root1 := Elkies28.K28R048.datum013.root
  root2 := Elkies28.K28R048.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9629, by decide⟩ ⟨9630, by decide⟩ ⟨9631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135244) = [(9629, 2), (9630, 2), (9631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum012 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum013 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum014 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum012 (mem048 Elkies28.K28R048.datum012 hm0) ⟨9629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum013 (mem048 Elkies28.K28R048.datum013 hm1) ⟨9630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum014 (mem048 Elkies28.K28R048.datum014 hm2) ⟨9631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135244

namespace Row135245
local instance : Fact (Nat.Prime 100913) := ⟨Elkies28.K28R048.datum019.prime⟩
noncomputable def split : SplitData 100913 where
  t0 := Elkies28.K28R048.datum019.translatedRoot
  t1 := Elkies28.K28R048.datum020.translatedRoot
  t2 := Elkies28.K28R048.datum021.translatedRoot
  exponent := Elkies28.K28R048.datum019.exponent
  root0 := Elkies28.K28R048.datum019.root
  root1 := Elkies28.K28R048.datum020.root
  root2 := Elkies28.K28R048.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9636, by decide⟩ ⟨9637, by decide⟩ ⟨9638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135245) = [(9636, 2), (9637, 2), (9638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum019 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum020 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum021 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum019 (mem048 Elkies28.K28R048.datum019 hm0) ⟨9636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum020 (mem048 Elkies28.K28R048.datum020 hm1) ⟨9637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum021 (mem048 Elkies28.K28R048.datum021 hm2) ⟨9638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135245

namespace Row135246
local instance : Fact (Nat.Prime 100927) := ⟨Elkies28.K28R048.datum022.prime⟩
noncomputable def split : SplitData 100927 where
  t0 := Elkies28.K28R048.datum022.translatedRoot
  t1 := Elkies28.K28R048.datum023.translatedRoot
  t2 := Elkies28.K28R048.datum024.translatedRoot
  exponent := Elkies28.K28R048.datum022.exponent
  root0 := Elkies28.K28R048.datum022.root
  root1 := Elkies28.K28R048.datum023.root
  root2 := Elkies28.K28R048.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9639, by decide⟩ ⟨9640, by decide⟩ ⟨9641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135246) = [(9639, 2), (9640, 2), (9641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum022 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum023 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum024 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum022 (mem048 Elkies28.K28R048.datum022 hm0) ⟨9639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum023 (mem048 Elkies28.K28R048.datum023 hm1) ⟨9640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum024 (mem048 Elkies28.K28R048.datum024 hm2) ⟨9641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135246

namespace Row135247
local instance : Fact (Nat.Prime 100931) := ⟨Elkies28.K28R048.datum025.prime⟩
noncomputable def split : SplitData 100931 where
  t0 := Elkies28.K28R048.datum025.translatedRoot
  t1 := Elkies28.K28R048.datum026.translatedRoot
  t2 := Elkies28.K28R048.datum027.translatedRoot
  exponent := Elkies28.K28R048.datum025.exponent
  root0 := Elkies28.K28R048.datum025.root
  root1 := Elkies28.K28R048.datum026.root
  root2 := Elkies28.K28R048.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 135247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨9642, by decide⟩ ⟨9643, by decide⟩ ⟨9644, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 135247) = [(9642, 2), (9643, 2), (9644, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum025 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum026 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R048.datum027 ∈ Elkies28.K28C048.rawData := by simp [Elkies28.K28C048.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R048.datum025 (mem048 Elkies28.K28R048.datum025 hm0) ⟨9642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum026 (mem048 Elkies28.K28R048.datum026 hm1) ⟨9643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R048.datum027 (mem048 Elkies28.K28R048.datum027 hm2) ⟨9644, by decide⟩ (by rfl)]
    exact split.class_relation

end Row135247

def part000 : List (Fin 149155) := [rowFin 135148, rowFin 135149, rowFin 135150, rowFin 135151, rowFin 135152, rowFin 135153, rowFin 135154, rowFin 135155, rowFin 135156, rowFin 135157]

def part001 : List (Fin 149155) := [rowFin 135158, rowFin 135159, rowFin 135160, rowFin 135161, rowFin 135162, rowFin 135163, rowFin 135164, rowFin 135165, rowFin 135166, rowFin 135167]

def part002 : List (Fin 149155) := [rowFin 135168, rowFin 135169, rowFin 135170, rowFin 135171, rowFin 135172, rowFin 135173, rowFin 135174, rowFin 135175, rowFin 135176, rowFin 135177]

def part003 : List (Fin 149155) := [rowFin 135178, rowFin 135179, rowFin 135180, rowFin 135181, rowFin 135182, rowFin 135183, rowFin 135184, rowFin 135185, rowFin 135186, rowFin 135187]

def part004 : List (Fin 149155) := [rowFin 135188, rowFin 135189, rowFin 135190, rowFin 135191, rowFin 135192, rowFin 135193, rowFin 135194, rowFin 135195, rowFin 135196, rowFin 135197]

def part005 : List (Fin 149155) := [rowFin 135198, rowFin 135199, rowFin 135200, rowFin 135201, rowFin 135202, rowFin 135203, rowFin 135204, rowFin 135205, rowFin 135206, rowFin 135207]

def part006 : List (Fin 149155) := [rowFin 135208, rowFin 135209, rowFin 135210, rowFin 135211, rowFin 135212, rowFin 135213, rowFin 135214, rowFin 135215, rowFin 135216, rowFin 135217]

def part007 : List (Fin 149155) := [rowFin 135218, rowFin 135219, rowFin 135220, rowFin 135221, rowFin 135222, rowFin 135223, rowFin 135224, rowFin 135225, rowFin 135226, rowFin 135227]

def part008 : List (Fin 149155) := [rowFin 135228, rowFin 135229, rowFin 135230, rowFin 135231, rowFin 135232, rowFin 135233, rowFin 135234, rowFin 135235, rowFin 135236, rowFin 135237]

def part009 : List (Fin 149155) := [rowFin 135238, rowFin 135239, rowFin 135240, rowFin 135241, rowFin 135242, rowFin 135243, rowFin 135244, rowFin 135245, rowFin 135246, rowFin 135247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135148.done (And.intro Row135149.done (And.intro Row135150.done (And.intro Row135151.done (And.intro Row135152.done (And.intro Row135153.done (And.intro Row135154.done (And.intro Row135155.done (And.intro Row135156.done (Row135157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135158.done (And.intro Row135159.done (And.intro Row135160.done (And.intro Row135161.done (And.intro Row135162.done (And.intro Row135163.done (And.intro Row135164.done (And.intro Row135165.done (And.intro Row135166.done (Row135167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135168.done (And.intro Row135169.done (And.intro Row135170.done (And.intro Row135171.done (And.intro Row135172.done (And.intro Row135173.done (And.intro Row135174.done (And.intro Row135175.done (And.intro Row135176.done (Row135177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135178.done (And.intro Row135179.done (And.intro Row135180.done (And.intro Row135181.done (And.intro Row135182.done (And.intro Row135183.done (And.intro Row135184.done (And.intro Row135185.done (And.intro Row135186.done (Row135187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135188.done (And.intro Row135189.done (And.intro Row135190.done (And.intro Row135191.done (And.intro Row135192.done (And.intro Row135193.done (And.intro Row135194.done (And.intro Row135195.done (And.intro Row135196.done (Row135197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135198.done (And.intro Row135199.done (And.intro Row135200.done (And.intro Row135201.done (And.intro Row135202.done (And.intro Row135203.done (And.intro Row135204.done (And.intro Row135205.done (And.intro Row135206.done (Row135207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135208.done (And.intro Row135209.done (And.intro Row135210.done (And.intro Row135211.done (And.intro Row135212.done (And.intro Row135213.done (And.intro Row135214.done (And.intro Row135215.done (And.intro Row135216.done (Row135217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135218.done (And.intro Row135219.done (And.intro Row135220.done (And.intro Row135221.done (And.intro Row135222.done (And.intro Row135223.done (And.intro Row135224.done (And.intro Row135225.done (And.intro Row135226.done (Row135227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135228.done (And.intro Row135229.done (And.intro Row135230.done (And.intro Row135231.done (And.intro Row135232.done (And.intro Row135233.done (And.intro Row135234.done (And.intro Row135235.done (And.intro Row135236.done (Row135237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row135238.done (And.intro Row135239.done (And.intro Row135240.done (And.intro Row135241.done (And.intro Row135242.done (And.intro Row135243.done (And.intro Row135244.done (And.intro Row135245.done (And.intro Row135246.done (Row135247.done)))))))))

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
end Elkies28.ScalarShards.G016
