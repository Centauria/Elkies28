import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q044
import roots.K28Q045
import roots.K28Q046

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G060
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem176 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C176.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))

private lemma mem177 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C177.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem178 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C178.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem179 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C179.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N022.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row139548
local instance : Fact (Nat.Prime 421339) := ⟨Elkies28.K28Q044.datum379.prime⟩
noncomputable def split : SplitData 421339 where
  t0 := Elkies28.K28Q044.datum379.translatedRoot
  t1 := Elkies28.K28Q044.datum380.translatedRoot
  t2 := Elkies28.K28Q044.datum381.translatedRoot
  exponent := Elkies28.K28Q044.datum379.exponent
  root0 := Elkies28.K28Q044.datum379.root
  root1 := Elkies28.K28Q044.datum380.root
  root2 := Elkies28.K28Q044.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139548)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35396, by decide⟩ ⟨35397, by decide⟩ ⟨35398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139548) = [(35396, 2), (35397, 2), (35398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum379 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum380 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum381 ∈ Elkies28.K28C176.rawData := by simp [Elkies28.K28C176.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum379 (mem176 Elkies28.K28Q044.datum379 hm0) ⟨35396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum380 (mem176 Elkies28.K28Q044.datum380 hm1) ⟨35397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum381 (mem176 Elkies28.K28Q044.datum381 hm2) ⟨35398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139548

namespace Row139549
local instance : Fact (Nat.Prime 421397) := ⟨Elkies28.K28Q044.datum383.prime⟩
noncomputable def split : SplitData 421397 where
  t0 := Elkies28.K28Q044.datum383.translatedRoot
  t1 := Elkies28.K28Q044.datum384.translatedRoot
  t2 := Elkies28.K28Q044.datum385.translatedRoot
  exponent := Elkies28.K28Q044.datum383.exponent
  root0 := Elkies28.K28Q044.datum383.root
  root1 := Elkies28.K28Q044.datum384.root
  root2 := Elkies28.K28Q044.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139549)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35400, by decide⟩ ⟨35401, by decide⟩ ⟨35402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139549) = [(35400, 2), (35401, 2), (35402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum383 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum384 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum385 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum383 (mem177 Elkies28.K28Q044.datum383 hm0) ⟨35400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum384 (mem177 Elkies28.K28Q044.datum384 hm1) ⟨35401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum385 (mem177 Elkies28.K28Q044.datum385 hm2) ⟨35402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139549

namespace Row139550
local instance : Fact (Nat.Prime 421459) := ⟨Elkies28.K28Q044.datum390.prime⟩
noncomputable def split : SplitData 421459 where
  t0 := Elkies28.K28Q044.datum390.translatedRoot
  t1 := Elkies28.K28Q044.datum391.translatedRoot
  t2 := Elkies28.K28Q044.datum392.translatedRoot
  exponent := Elkies28.K28Q044.datum390.exponent
  root0 := Elkies28.K28Q044.datum390.root
  root1 := Elkies28.K28Q044.datum391.root
  root2 := Elkies28.K28Q044.datum392.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139550)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35407, by decide⟩ ⟨35408, by decide⟩ ⟨35409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139550) = [(35407, 2), (35408, 2), (35409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum390 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum391 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum392 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum390 (mem177 Elkies28.K28Q044.datum390 hm0) ⟨35407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum391 (mem177 Elkies28.K28Q044.datum391 hm1) ⟨35408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum392 (mem177 Elkies28.K28Q044.datum392 hm2) ⟨35409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139550

namespace Row139551
local instance : Fact (Nat.Prime 421469) := ⟨Elkies28.K28Q044.datum393.prime⟩
noncomputable def split : SplitData 421469 where
  t0 := Elkies28.K28Q044.datum393.translatedRoot
  t1 := Elkies28.K28Q044.datum394.translatedRoot
  t2 := Elkies28.K28Q044.datum395.translatedRoot
  exponent := Elkies28.K28Q044.datum393.exponent
  root0 := Elkies28.K28Q044.datum393.root
  root1 := Elkies28.K28Q044.datum394.root
  root2 := Elkies28.K28Q044.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139551)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35410, by decide⟩ ⟨35411, by decide⟩ ⟨35412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139551) = [(35410, 2), (35411, 2), (35412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum393 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum394 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum395 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum393 (mem177 Elkies28.K28Q044.datum393 hm0) ⟨35410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum394 (mem177 Elkies28.K28Q044.datum394 hm1) ⟨35411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum395 (mem177 Elkies28.K28Q044.datum395 hm2) ⟨35412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139551

namespace Row139552
local instance : Fact (Nat.Prime 421493) := ⟨Elkies28.K28Q044.datum397.prime⟩
noncomputable def split : SplitData 421493 where
  t0 := Elkies28.K28Q044.datum397.translatedRoot
  t1 := Elkies28.K28Q044.datum398.translatedRoot
  t2 := Elkies28.K28Q044.datum399.translatedRoot
  exponent := Elkies28.K28Q044.datum397.exponent
  root0 := Elkies28.K28Q044.datum397.root
  root1 := Elkies28.K28Q044.datum398.root
  root2 := Elkies28.K28Q044.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139552)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35414, by decide⟩ ⟨35415, by decide⟩ ⟨35416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139552) = [(35414, 2), (35415, 2), (35416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum397 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum398 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q044.datum399 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q044.datum397 (mem177 Elkies28.K28Q044.datum397 hm0) ⟨35414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum398 (mem177 Elkies28.K28Q044.datum398 hm1) ⟨35415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q044.datum399 (mem177 Elkies28.K28Q044.datum399 hm2) ⟨35416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139552

namespace Row139553
local instance : Fact (Nat.Prime 421609) := ⟨Elkies28.K28Q045.datum001.prime⟩
noncomputable def split : SplitData 421609 where
  t0 := Elkies28.K28Q045.datum001.translatedRoot
  t1 := Elkies28.K28Q045.datum002.translatedRoot
  t2 := Elkies28.K28Q045.datum003.translatedRoot
  exponent := Elkies28.K28Q045.datum001.exponent
  root0 := Elkies28.K28Q045.datum001.root
  root1 := Elkies28.K28Q045.datum002.root
  root2 := Elkies28.K28Q045.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139553)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35418, by decide⟩ ⟨35419, by decide⟩ ⟨35420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139553) = [(35418, 2), (35419, 2), (35420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum001 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum002 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum003 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum001 (mem177 Elkies28.K28Q045.datum001 hm0) ⟨35418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum002 (mem177 Elkies28.K28Q045.datum002 hm1) ⟨35419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum003 (mem177 Elkies28.K28Q045.datum003 hm2) ⟨35420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139553

namespace Row139554
local instance : Fact (Nat.Prime 421699) := ⟨Elkies28.K28Q045.datum009.prime⟩
noncomputable def split : SplitData 421699 where
  t0 := Elkies28.K28Q045.datum009.translatedRoot
  t1 := Elkies28.K28Q045.datum010.translatedRoot
  t2 := Elkies28.K28Q045.datum011.translatedRoot
  exponent := Elkies28.K28Q045.datum009.exponent
  root0 := Elkies28.K28Q045.datum009.root
  root1 := Elkies28.K28Q045.datum010.root
  root2 := Elkies28.K28Q045.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139554)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35426, by decide⟩ ⟨35427, by decide⟩ ⟨35428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139554) = [(35426, 2), (35427, 2), (35428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum009 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum010 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum011 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum009 (mem177 Elkies28.K28Q045.datum009 hm0) ⟨35426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum010 (mem177 Elkies28.K28Q045.datum010 hm1) ⟨35427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum011 (mem177 Elkies28.K28Q045.datum011 hm2) ⟨35428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139554

namespace Row139555
local instance : Fact (Nat.Prime 421703) := ⟨Elkies28.K28Q045.datum012.prime⟩
noncomputable def split : SplitData 421703 where
  t0 := Elkies28.K28Q045.datum012.translatedRoot
  t1 := Elkies28.K28Q045.datum013.translatedRoot
  t2 := Elkies28.K28Q045.datum014.translatedRoot
  exponent := Elkies28.K28Q045.datum012.exponent
  root0 := Elkies28.K28Q045.datum012.root
  root1 := Elkies28.K28Q045.datum013.root
  root2 := Elkies28.K28Q045.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139555)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35429, by decide⟩ ⟨35430, by decide⟩ ⟨35431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139555) = [(35429, 2), (35430, 2), (35431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum012 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum013 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum014 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum012 (mem177 Elkies28.K28Q045.datum012 hm0) ⟨35429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum013 (mem177 Elkies28.K28Q045.datum013 hm1) ⟨35430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum014 (mem177 Elkies28.K28Q045.datum014 hm2) ⟨35431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139555

namespace Row139556
local instance : Fact (Nat.Prime 421711) := ⟨Elkies28.K28Q045.datum016.prime⟩
noncomputable def split : SplitData 421711 where
  t0 := Elkies28.K28Q045.datum016.translatedRoot
  t1 := Elkies28.K28Q045.datum017.translatedRoot
  t2 := Elkies28.K28Q045.datum018.translatedRoot
  exponent := Elkies28.K28Q045.datum016.exponent
  root0 := Elkies28.K28Q045.datum016.root
  root1 := Elkies28.K28Q045.datum017.root
  root2 := Elkies28.K28Q045.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139556)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35433, by decide⟩ ⟨35434, by decide⟩ ⟨35435, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139556) = [(35433, 2), (35434, 2), (35435, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum016 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum017 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum018 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum016 (mem177 Elkies28.K28Q045.datum016 hm0) ⟨35433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum017 (mem177 Elkies28.K28Q045.datum017 hm1) ⟨35434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum018 (mem177 Elkies28.K28Q045.datum018 hm2) ⟨35435, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139556

namespace Row139557
local instance : Fact (Nat.Prime 421717) := ⟨Elkies28.K28Q045.datum019.prime⟩
noncomputable def split : SplitData 421717 where
  t0 := Elkies28.K28Q045.datum019.translatedRoot
  t1 := Elkies28.K28Q045.datum020.translatedRoot
  t2 := Elkies28.K28Q045.datum021.translatedRoot
  exponent := Elkies28.K28Q045.datum019.exponent
  root0 := Elkies28.K28Q045.datum019.root
  root1 := Elkies28.K28Q045.datum020.root
  root2 := Elkies28.K28Q045.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139557)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35436, by decide⟩ ⟨35437, by decide⟩ ⟨35438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139557) = [(35436, 2), (35437, 2), (35438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum019 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum020 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum021 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum019 (mem177 Elkies28.K28Q045.datum019 hm0) ⟨35436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum020 (mem177 Elkies28.K28Q045.datum020 hm1) ⟨35437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum021 (mem177 Elkies28.K28Q045.datum021 hm2) ⟨35438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139557

namespace Row139558
local instance : Fact (Nat.Prime 421987) := ⟨Elkies28.K28Q045.datum031.prime⟩
noncomputable def split : SplitData 421987 where
  t0 := Elkies28.K28Q045.datum031.translatedRoot
  t1 := Elkies28.K28Q045.datum032.translatedRoot
  t2 := Elkies28.K28Q045.datum033.translatedRoot
  exponent := Elkies28.K28Q045.datum031.exponent
  root0 := Elkies28.K28Q045.datum031.root
  root1 := Elkies28.K28Q045.datum032.root
  root2 := Elkies28.K28Q045.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139558)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35448, by decide⟩ ⟨35449, by decide⟩ ⟨35450, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139558) = [(35448, 2), (35449, 2), (35450, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum031 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum032 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum033 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum031 (mem177 Elkies28.K28Q045.datum031 hm0) ⟨35448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum032 (mem177 Elkies28.K28Q045.datum032 hm1) ⟨35449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum033 (mem177 Elkies28.K28Q045.datum033 hm2) ⟨35450, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139558

namespace Row139559
local instance : Fact (Nat.Prime 422069) := ⟨Elkies28.K28Q045.datum038.prime⟩
noncomputable def split : SplitData 422069 where
  t0 := Elkies28.K28Q045.datum038.translatedRoot
  t1 := Elkies28.K28Q045.datum039.translatedRoot
  t2 := Elkies28.K28Q045.datum040.translatedRoot
  exponent := Elkies28.K28Q045.datum038.exponent
  root0 := Elkies28.K28Q045.datum038.root
  root1 := Elkies28.K28Q045.datum039.root
  root2 := Elkies28.K28Q045.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139559)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35455, by decide⟩ ⟨35456, by decide⟩ ⟨35457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139559) = [(35455, 2), (35456, 2), (35457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum038 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum039 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum040 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum038 (mem177 Elkies28.K28Q045.datum038 hm0) ⟨35455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum039 (mem177 Elkies28.K28Q045.datum039 hm1) ⟨35456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum040 (mem177 Elkies28.K28Q045.datum040 hm2) ⟨35457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139559

namespace Row139560
local instance : Fact (Nat.Prime 422137) := ⟨Elkies28.K28Q045.datum046.prime⟩
noncomputable def split : SplitData 422137 where
  t0 := Elkies28.K28Q045.datum046.translatedRoot
  t1 := Elkies28.K28Q045.datum047.translatedRoot
  t2 := Elkies28.K28Q045.datum048.translatedRoot
  exponent := Elkies28.K28Q045.datum046.exponent
  root0 := Elkies28.K28Q045.datum046.root
  root1 := Elkies28.K28Q045.datum047.root
  root2 := Elkies28.K28Q045.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139560)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35463, by decide⟩ ⟨35464, by decide⟩ ⟨35465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139560) = [(35463, 2), (35464, 2), (35465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum046 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum047 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum048 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum046 (mem177 Elkies28.K28Q045.datum046 hm0) ⟨35463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum047 (mem177 Elkies28.K28Q045.datum047 hm1) ⟨35464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum048 (mem177 Elkies28.K28Q045.datum048 hm2) ⟨35465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139560

namespace Row139561
local instance : Fact (Nat.Prime 422209) := ⟨Elkies28.K28Q045.datum050.prime⟩
noncomputable def split : SplitData 422209 where
  t0 := Elkies28.K28Q045.datum050.translatedRoot
  t1 := Elkies28.K28Q045.datum051.translatedRoot
  t2 := Elkies28.K28Q045.datum052.translatedRoot
  exponent := Elkies28.K28Q045.datum050.exponent
  root0 := Elkies28.K28Q045.datum050.root
  root1 := Elkies28.K28Q045.datum051.root
  root2 := Elkies28.K28Q045.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139561)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35467, by decide⟩ ⟨35468, by decide⟩ ⟨35469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139561) = [(35467, 2), (35468, 2), (35469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum050 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum051 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum052 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum050 (mem177 Elkies28.K28Q045.datum050 hm0) ⟨35467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum051 (mem177 Elkies28.K28Q045.datum051 hm1) ⟨35468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum052 (mem177 Elkies28.K28Q045.datum052 hm2) ⟨35469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139561

namespace Row139562
local instance : Fact (Nat.Prime 422239) := ⟨Elkies28.K28Q045.datum054.prime⟩
noncomputable def split : SplitData 422239 where
  t0 := Elkies28.K28Q045.datum054.translatedRoot
  t1 := Elkies28.K28Q045.datum055.translatedRoot
  t2 := Elkies28.K28Q045.datum056.translatedRoot
  exponent := Elkies28.K28Q045.datum054.exponent
  root0 := Elkies28.K28Q045.datum054.root
  root1 := Elkies28.K28Q045.datum055.root
  root2 := Elkies28.K28Q045.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139562)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35471, by decide⟩ ⟨35472, by decide⟩ ⟨35473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139562) = [(35471, 2), (35472, 2), (35473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum054 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum055 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum056 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum054 (mem177 Elkies28.K28Q045.datum054 hm0) ⟨35471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum055 (mem177 Elkies28.K28Q045.datum055 hm1) ⟨35472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum056 (mem177 Elkies28.K28Q045.datum056 hm2) ⟨35473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139562

namespace Row139563
local instance : Fact (Nat.Prime 422243) := ⟨Elkies28.K28Q045.datum057.prime⟩
noncomputable def split : SplitData 422243 where
  t0 := Elkies28.K28Q045.datum057.translatedRoot
  t1 := Elkies28.K28Q045.datum058.translatedRoot
  t2 := Elkies28.K28Q045.datum059.translatedRoot
  exponent := Elkies28.K28Q045.datum057.exponent
  root0 := Elkies28.K28Q045.datum057.root
  root1 := Elkies28.K28Q045.datum058.root
  root2 := Elkies28.K28Q045.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139563)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35474, by decide⟩ ⟨35475, by decide⟩ ⟨35476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139563) = [(35474, 2), (35475, 2), (35476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum057 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum058 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum059 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum057 (mem177 Elkies28.K28Q045.datum057 hm0) ⟨35474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum058 (mem177 Elkies28.K28Q045.datum058 hm1) ⟨35475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum059 (mem177 Elkies28.K28Q045.datum059 hm2) ⟨35476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139563

namespace Row139564
local instance : Fact (Nat.Prime 422249) := ⟨Elkies28.K28Q045.datum060.prime⟩
noncomputable def split : SplitData 422249 where
  t0 := Elkies28.K28Q045.datum060.translatedRoot
  t1 := Elkies28.K28Q045.datum061.translatedRoot
  t2 := Elkies28.K28Q045.datum062.translatedRoot
  exponent := Elkies28.K28Q045.datum060.exponent
  root0 := Elkies28.K28Q045.datum060.root
  root1 := Elkies28.K28Q045.datum061.root
  root2 := Elkies28.K28Q045.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139564)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35477, by decide⟩ ⟨35478, by decide⟩ ⟨35479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139564) = [(35477, 2), (35478, 2), (35479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum060 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum061 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum062 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum060 (mem177 Elkies28.K28Q045.datum060 hm0) ⟨35477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum061 (mem177 Elkies28.K28Q045.datum061 hm1) ⟨35478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum062 (mem177 Elkies28.K28Q045.datum062 hm2) ⟨35479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139564

namespace Row139565
local instance : Fact (Nat.Prime 422287) := ⟨Elkies28.K28Q045.datum064.prime⟩
noncomputable def split : SplitData 422287 where
  t0 := Elkies28.K28Q045.datum064.translatedRoot
  t1 := Elkies28.K28Q045.datum065.translatedRoot
  t2 := Elkies28.K28Q045.datum066.translatedRoot
  exponent := Elkies28.K28Q045.datum064.exponent
  root0 := Elkies28.K28Q045.datum064.root
  root1 := Elkies28.K28Q045.datum065.root
  root2 := Elkies28.K28Q045.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139565)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35481, by decide⟩ ⟨35482, by decide⟩ ⟨35483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139565) = [(35481, 2), (35482, 2), (35483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum064 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum065 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum066 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum064 (mem177 Elkies28.K28Q045.datum064 hm0) ⟨35481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum065 (mem177 Elkies28.K28Q045.datum065 hm1) ⟨35482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum066 (mem177 Elkies28.K28Q045.datum066 hm2) ⟨35483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139565

namespace Row139566
local instance : Fact (Nat.Prime 422321) := ⟨Elkies28.K28Q045.datum068.prime⟩
noncomputable def split : SplitData 422321 where
  t0 := Elkies28.K28Q045.datum068.translatedRoot
  t1 := Elkies28.K28Q045.datum069.translatedRoot
  t2 := Elkies28.K28Q045.datum070.translatedRoot
  exponent := Elkies28.K28Q045.datum068.exponent
  root0 := Elkies28.K28Q045.datum068.root
  root1 := Elkies28.K28Q045.datum069.root
  root2 := Elkies28.K28Q045.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139566)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35485, by decide⟩ ⟨35486, by decide⟩ ⟨35487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139566) = [(35485, 2), (35486, 2), (35487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum068 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum069 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum070 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum068 (mem177 Elkies28.K28Q045.datum068 hm0) ⟨35485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum069 (mem177 Elkies28.K28Q045.datum069 hm1) ⟨35486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum070 (mem177 Elkies28.K28Q045.datum070 hm2) ⟨35487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139566

namespace Row139567
local instance : Fact (Nat.Prime 422353) := ⟨Elkies28.K28Q045.datum072.prime⟩
noncomputable def split : SplitData 422353 where
  t0 := Elkies28.K28Q045.datum072.translatedRoot
  t1 := Elkies28.K28Q045.datum073.translatedRoot
  t2 := Elkies28.K28Q045.datum074.translatedRoot
  exponent := Elkies28.K28Q045.datum072.exponent
  root0 := Elkies28.K28Q045.datum072.root
  root1 := Elkies28.K28Q045.datum073.root
  root2 := Elkies28.K28Q045.datum074.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139567)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35489, by decide⟩ ⟨35490, by decide⟩ ⟨35491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139567) = [(35489, 2), (35490, 2), (35491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum072 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum073 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum074 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum072 (mem177 Elkies28.K28Q045.datum072 hm0) ⟨35489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum073 (mem177 Elkies28.K28Q045.datum073 hm1) ⟨35490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum074 (mem177 Elkies28.K28Q045.datum074 hm2) ⟨35491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139567

namespace Row139568
local instance : Fact (Nat.Prime 422453) := ⟨Elkies28.K28Q045.datum077.prime⟩
noncomputable def split : SplitData 422453 where
  t0 := Elkies28.K28Q045.datum077.translatedRoot
  t1 := Elkies28.K28Q045.datum078.translatedRoot
  t2 := Elkies28.K28Q045.datum079.translatedRoot
  exponent := Elkies28.K28Q045.datum077.exponent
  root0 := Elkies28.K28Q045.datum077.root
  root1 := Elkies28.K28Q045.datum078.root
  root2 := Elkies28.K28Q045.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139568)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35494, by decide⟩ ⟨35495, by decide⟩ ⟨35496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139568) = [(35494, 2), (35495, 2), (35496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum077 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum078 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum079 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum077 (mem177 Elkies28.K28Q045.datum077 hm0) ⟨35494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum078 (mem177 Elkies28.K28Q045.datum078 hm1) ⟨35495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum079 (mem177 Elkies28.K28Q045.datum079 hm2) ⟨35496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139568

namespace Row139569
local instance : Fact (Nat.Prime 422549) := ⟨Elkies28.K28Q045.datum082.prime⟩
noncomputable def split : SplitData 422549 where
  t0 := Elkies28.K28Q045.datum082.translatedRoot
  t1 := Elkies28.K28Q045.datum083.translatedRoot
  t2 := Elkies28.K28Q045.datum084.translatedRoot
  exponent := Elkies28.K28Q045.datum082.exponent
  root0 := Elkies28.K28Q045.datum082.root
  root1 := Elkies28.K28Q045.datum083.root
  root2 := Elkies28.K28Q045.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139569)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35499, by decide⟩ ⟨35500, by decide⟩ ⟨35501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139569) = [(35499, 2), (35500, 2), (35501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum082 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum083 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum084 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum082 (mem177 Elkies28.K28Q045.datum082 hm0) ⟨35499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum083 (mem177 Elkies28.K28Q045.datum083 hm1) ⟨35500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum084 (mem177 Elkies28.K28Q045.datum084 hm2) ⟨35501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139569

namespace Row139570
local instance : Fact (Nat.Prime 422551) := ⟨Elkies28.K28Q045.datum085.prime⟩
noncomputable def split : SplitData 422551 where
  t0 := Elkies28.K28Q045.datum085.translatedRoot
  t1 := Elkies28.K28Q045.datum086.translatedRoot
  t2 := Elkies28.K28Q045.datum087.translatedRoot
  exponent := Elkies28.K28Q045.datum085.exponent
  root0 := Elkies28.K28Q045.datum085.root
  root1 := Elkies28.K28Q045.datum086.root
  root2 := Elkies28.K28Q045.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139570)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35502, by decide⟩ ⟨35503, by decide⟩ ⟨35504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139570) = [(35502, 2), (35503, 2), (35504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum085 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum086 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum087 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum085 (mem177 Elkies28.K28Q045.datum085 hm0) ⟨35502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum086 (mem177 Elkies28.K28Q045.datum086 hm1) ⟨35503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum087 (mem177 Elkies28.K28Q045.datum087 hm2) ⟨35504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139570

namespace Row139571
local instance : Fact (Nat.Prime 422711) := ⟨Elkies28.K28Q045.datum096.prime⟩
noncomputable def split : SplitData 422711 where
  t0 := Elkies28.K28Q045.datum096.translatedRoot
  t1 := Elkies28.K28Q045.datum097.translatedRoot
  t2 := Elkies28.K28Q045.datum098.translatedRoot
  exponent := Elkies28.K28Q045.datum096.exponent
  root0 := Elkies28.K28Q045.datum096.root
  root1 := Elkies28.K28Q045.datum097.root
  root2 := Elkies28.K28Q045.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139571)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35513, by decide⟩ ⟨35514, by decide⟩ ⟨35515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139571) = [(35513, 2), (35514, 2), (35515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum096 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum097 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum098 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum096 (mem177 Elkies28.K28Q045.datum096 hm0) ⟨35513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum097 (mem177 Elkies28.K28Q045.datum097 hm1) ⟨35514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum098 (mem177 Elkies28.K28Q045.datum098 hm2) ⟨35515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139571

namespace Row139572
local instance : Fact (Nat.Prime 422749) := ⟨Elkies28.K28Q045.datum099.prime⟩
noncomputable def split : SplitData 422749 where
  t0 := Elkies28.K28Q045.datum099.translatedRoot
  t1 := Elkies28.K28Q045.datum100.translatedRoot
  t2 := Elkies28.K28Q045.datum101.translatedRoot
  exponent := Elkies28.K28Q045.datum099.exponent
  root0 := Elkies28.K28Q045.datum099.root
  root1 := Elkies28.K28Q045.datum100.root
  root2 := Elkies28.K28Q045.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139572)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35516, by decide⟩ ⟨35517, by decide⟩ ⟨35518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139572) = [(35516, 2), (35517, 2), (35518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum099 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum100 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum101 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum099 (mem177 Elkies28.K28Q045.datum099 hm0) ⟨35516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum100 (mem177 Elkies28.K28Q045.datum100 hm1) ⟨35517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum101 (mem177 Elkies28.K28Q045.datum101 hm2) ⟨35518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139572

namespace Row139573
local instance : Fact (Nat.Prime 422759) := ⟨Elkies28.K28Q045.datum102.prime⟩
noncomputable def split : SplitData 422759 where
  t0 := Elkies28.K28Q045.datum102.translatedRoot
  t1 := Elkies28.K28Q045.datum103.translatedRoot
  t2 := Elkies28.K28Q045.datum104.translatedRoot
  exponent := Elkies28.K28Q045.datum102.exponent
  root0 := Elkies28.K28Q045.datum102.root
  root1 := Elkies28.K28Q045.datum103.root
  root2 := Elkies28.K28Q045.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139573)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35519, by decide⟩ ⟨35520, by decide⟩ ⟨35521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139573) = [(35519, 2), (35520, 2), (35521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum102 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum103 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum104 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum102 (mem177 Elkies28.K28Q045.datum102 hm0) ⟨35519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum103 (mem177 Elkies28.K28Q045.datum103 hm1) ⟨35520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum104 (mem177 Elkies28.K28Q045.datum104 hm2) ⟨35521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139573

namespace Row139574
local instance : Fact (Nat.Prime 422879) := ⟨Elkies28.K28Q045.datum113.prime⟩
noncomputable def split : SplitData 422879 where
  t0 := Elkies28.K28Q045.datum113.translatedRoot
  t1 := Elkies28.K28Q045.datum114.translatedRoot
  t2 := Elkies28.K28Q045.datum115.translatedRoot
  exponent := Elkies28.K28Q045.datum113.exponent
  root0 := Elkies28.K28Q045.datum113.root
  root1 := Elkies28.K28Q045.datum114.root
  root2 := Elkies28.K28Q045.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139574)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35530, by decide⟩ ⟨35531, by decide⟩ ⟨35532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139574) = [(35530, 2), (35531, 2), (35532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum113 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum114 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum115 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum113 (mem177 Elkies28.K28Q045.datum113 hm0) ⟨35530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum114 (mem177 Elkies28.K28Q045.datum114 hm1) ⟨35531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum115 (mem177 Elkies28.K28Q045.datum115 hm2) ⟨35532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139574

namespace Row139575
local instance : Fact (Nat.Prime 422927) := ⟨Elkies28.K28Q045.datum118.prime⟩
noncomputable def split : SplitData 422927 where
  t0 := Elkies28.K28Q045.datum118.translatedRoot
  t1 := Elkies28.K28Q045.datum119.translatedRoot
  t2 := Elkies28.K28Q045.datum120.translatedRoot
  exponent := Elkies28.K28Q045.datum118.exponent
  root0 := Elkies28.K28Q045.datum118.root
  root1 := Elkies28.K28Q045.datum119.root
  root2 := Elkies28.K28Q045.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139575)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35535, by decide⟩ ⟨35536, by decide⟩ ⟨35537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139575) = [(35535, 2), (35536, 2), (35537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum118 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum119 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum120 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum118 (mem177 Elkies28.K28Q045.datum118 hm0) ⟨35535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum119 (mem177 Elkies28.K28Q045.datum119 hm1) ⟨35536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum120 (mem177 Elkies28.K28Q045.datum120 hm2) ⟨35537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139575

namespace Row139576
local instance : Fact (Nat.Prime 423109) := ⟨Elkies28.K28Q045.datum132.prime⟩
noncomputable def split : SplitData 423109 where
  t0 := Elkies28.K28Q045.datum132.translatedRoot
  t1 := Elkies28.K28Q045.datum133.translatedRoot
  t2 := Elkies28.K28Q045.datum134.translatedRoot
  exponent := Elkies28.K28Q045.datum132.exponent
  root0 := Elkies28.K28Q045.datum132.root
  root1 := Elkies28.K28Q045.datum133.root
  root2 := Elkies28.K28Q045.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139576)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35549, by decide⟩ ⟨35550, by decide⟩ ⟨35551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139576) = [(35549, 2), (35550, 2), (35551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum132 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum133 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum134 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum132 (mem177 Elkies28.K28Q045.datum132 hm0) ⟨35549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum133 (mem177 Elkies28.K28Q045.datum133 hm1) ⟨35550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum134 (mem177 Elkies28.K28Q045.datum134 hm2) ⟨35551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139576

namespace Row139577
local instance : Fact (Nat.Prime 423127) := ⟨Elkies28.K28Q045.datum135.prime⟩
noncomputable def split : SplitData 423127 where
  t0 := Elkies28.K28Q045.datum135.translatedRoot
  t1 := Elkies28.K28Q045.datum136.translatedRoot
  t2 := Elkies28.K28Q045.datum137.translatedRoot
  exponent := Elkies28.K28Q045.datum135.exponent
  root0 := Elkies28.K28Q045.datum135.root
  root1 := Elkies28.K28Q045.datum136.root
  root2 := Elkies28.K28Q045.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139577)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35552, by decide⟩ ⟨35553, by decide⟩ ⟨35554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139577) = [(35552, 2), (35553, 2), (35554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum135 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum136 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum137 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum135 (mem177 Elkies28.K28Q045.datum135 hm0) ⟨35552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum136 (mem177 Elkies28.K28Q045.datum136 hm1) ⟨35553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum137 (mem177 Elkies28.K28Q045.datum137 hm2) ⟨35554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139577

namespace Row139578
local instance : Fact (Nat.Prime 423179) := ⟨Elkies28.K28Q045.datum139.prime⟩
noncomputable def split : SplitData 423179 where
  t0 := Elkies28.K28Q045.datum139.translatedRoot
  t1 := Elkies28.K28Q045.datum140.translatedRoot
  t2 := Elkies28.K28Q045.datum141.translatedRoot
  exponent := Elkies28.K28Q045.datum139.exponent
  root0 := Elkies28.K28Q045.datum139.root
  root1 := Elkies28.K28Q045.datum140.root
  root2 := Elkies28.K28Q045.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139578)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35556, by decide⟩ ⟨35557, by decide⟩ ⟨35558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139578) = [(35556, 2), (35557, 2), (35558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum139 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum140 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum141 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum139 (mem177 Elkies28.K28Q045.datum139 hm0) ⟨35556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum140 (mem177 Elkies28.K28Q045.datum140 hm1) ⟨35557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum141 (mem177 Elkies28.K28Q045.datum141 hm2) ⟨35558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139578

namespace Row139579
local instance : Fact (Nat.Prime 423191) := ⟨Elkies28.K28Q045.datum142.prime⟩
noncomputable def split : SplitData 423191 where
  t0 := Elkies28.K28Q045.datum142.translatedRoot
  t1 := Elkies28.K28Q045.datum143.translatedRoot
  t2 := Elkies28.K28Q045.datum144.translatedRoot
  exponent := Elkies28.K28Q045.datum142.exponent
  root0 := Elkies28.K28Q045.datum142.root
  root1 := Elkies28.K28Q045.datum143.root
  root2 := Elkies28.K28Q045.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139579)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35559, by decide⟩ ⟨35560, by decide⟩ ⟨35561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139579) = [(35559, 2), (35560, 2), (35561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum142 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum143 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum144 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum142 (mem177 Elkies28.K28Q045.datum142 hm0) ⟨35559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum143 (mem177 Elkies28.K28Q045.datum143 hm1) ⟨35560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum144 (mem177 Elkies28.K28Q045.datum144 hm2) ⟨35561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139579

namespace Row139580
local instance : Fact (Nat.Prime 423209) := ⟨Elkies28.K28Q045.datum145.prime⟩
noncomputable def split : SplitData 423209 where
  t0 := Elkies28.K28Q045.datum145.translatedRoot
  t1 := Elkies28.K28Q045.datum146.translatedRoot
  t2 := Elkies28.K28Q045.datum147.translatedRoot
  exponent := Elkies28.K28Q045.datum145.exponent
  root0 := Elkies28.K28Q045.datum145.root
  root1 := Elkies28.K28Q045.datum146.root
  root2 := Elkies28.K28Q045.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139580)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35562, by decide⟩ ⟨35563, by decide⟩ ⟨35564, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139580) = [(35562, 2), (35563, 2), (35564, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum145 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum146 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum147 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum145 (mem177 Elkies28.K28Q045.datum145 hm0) ⟨35562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum146 (mem177 Elkies28.K28Q045.datum146 hm1) ⟨35563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum147 (mem177 Elkies28.K28Q045.datum147 hm2) ⟨35564, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139580

namespace Row139581
local instance : Fact (Nat.Prime 423221) := ⟨Elkies28.K28Q045.datum148.prime⟩
noncomputable def split : SplitData 423221 where
  t0 := Elkies28.K28Q045.datum148.translatedRoot
  t1 := Elkies28.K28Q045.datum149.translatedRoot
  t2 := Elkies28.K28Q045.datum150.translatedRoot
  exponent := Elkies28.K28Q045.datum148.exponent
  root0 := Elkies28.K28Q045.datum148.root
  root1 := Elkies28.K28Q045.datum149.root
  root2 := Elkies28.K28Q045.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139581)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35565, by decide⟩ ⟨35566, by decide⟩ ⟨35567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139581) = [(35565, 2), (35566, 2), (35567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum148 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum149 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum150 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum148 (mem177 Elkies28.K28Q045.datum148 hm0) ⟨35565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum149 (mem177 Elkies28.K28Q045.datum149 hm1) ⟨35566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum150 (mem177 Elkies28.K28Q045.datum150 hm2) ⟨35567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139581

namespace Row139582
local instance : Fact (Nat.Prime 423341) := ⟨Elkies28.K28Q045.datum158.prime⟩
noncomputable def split : SplitData 423341 where
  t0 := Elkies28.K28Q045.datum158.translatedRoot
  t1 := Elkies28.K28Q045.datum159.translatedRoot
  t2 := Elkies28.K28Q045.datum160.translatedRoot
  exponent := Elkies28.K28Q045.datum158.exponent
  root0 := Elkies28.K28Q045.datum158.root
  root1 := Elkies28.K28Q045.datum159.root
  root2 := Elkies28.K28Q045.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139582)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35575, by decide⟩ ⟨35576, by decide⟩ ⟨35577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139582) = [(35575, 2), (35576, 2), (35577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum158 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum159 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum160 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum158 (mem177 Elkies28.K28Q045.datum158 hm0) ⟨35575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum159 (mem177 Elkies28.K28Q045.datum159 hm1) ⟨35576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum160 (mem177 Elkies28.K28Q045.datum160 hm2) ⟨35577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139582

namespace Row139583
local instance : Fact (Nat.Prime 423461) := ⟨Elkies28.K28Q045.datum165.prime⟩
noncomputable def split : SplitData 423461 where
  t0 := Elkies28.K28Q045.datum165.translatedRoot
  t1 := Elkies28.K28Q045.datum166.translatedRoot
  t2 := Elkies28.K28Q045.datum167.translatedRoot
  exponent := Elkies28.K28Q045.datum165.exponent
  root0 := Elkies28.K28Q045.datum165.root
  root1 := Elkies28.K28Q045.datum166.root
  root2 := Elkies28.K28Q045.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139583)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35582, by decide⟩ ⟨35583, by decide⟩ ⟨35584, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139583) = [(35582, 2), (35583, 2), (35584, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum165 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum166 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum167 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum165 (mem177 Elkies28.K28Q045.datum165 hm0) ⟨35582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum166 (mem177 Elkies28.K28Q045.datum166 hm1) ⟨35583, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum167 (mem177 Elkies28.K28Q045.datum167 hm2) ⟨35584, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139583

namespace Row139584
local instance : Fact (Nat.Prime 423547) := ⟨Elkies28.K28Q045.datum172.prime⟩
noncomputable def split : SplitData 423547 where
  t0 := Elkies28.K28Q045.datum172.translatedRoot
  t1 := Elkies28.K28Q045.datum173.translatedRoot
  t2 := Elkies28.K28Q045.datum174.translatedRoot
  exponent := Elkies28.K28Q045.datum172.exponent
  root0 := Elkies28.K28Q045.datum172.root
  root1 := Elkies28.K28Q045.datum173.root
  root2 := Elkies28.K28Q045.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139584)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35589, by decide⟩ ⟨35590, by decide⟩ ⟨35591, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139584) = [(35589, 2), (35590, 2), (35591, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum172 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum173 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum174 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum172 (mem177 Elkies28.K28Q045.datum172 hm0) ⟨35589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum173 (mem177 Elkies28.K28Q045.datum173 hm1) ⟨35590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum174 (mem177 Elkies28.K28Q045.datum174 hm2) ⟨35591, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139584

namespace Row139585
local instance : Fact (Nat.Prime 423559) := ⟨Elkies28.K28Q045.datum175.prime⟩
noncomputable def split : SplitData 423559 where
  t0 := Elkies28.K28Q045.datum175.translatedRoot
  t1 := Elkies28.K28Q045.datum176.translatedRoot
  t2 := Elkies28.K28Q045.datum177.translatedRoot
  exponent := Elkies28.K28Q045.datum175.exponent
  root0 := Elkies28.K28Q045.datum175.root
  root1 := Elkies28.K28Q045.datum176.root
  root2 := Elkies28.K28Q045.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139585)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35592, by decide⟩ ⟨35593, by decide⟩ ⟨35594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139585) = [(35592, 2), (35593, 2), (35594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum175 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum176 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum177 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum175 (mem177 Elkies28.K28Q045.datum175 hm0) ⟨35592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum176 (mem177 Elkies28.K28Q045.datum176 hm1) ⟨35593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum177 (mem177 Elkies28.K28Q045.datum177 hm2) ⟨35594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139585

namespace Row139586
local instance : Fact (Nat.Prime 423601) := ⟨Elkies28.K28Q045.datum179.prime⟩
noncomputable def split : SplitData 423601 where
  t0 := Elkies28.K28Q045.datum179.translatedRoot
  t1 := Elkies28.K28Q045.datum180.translatedRoot
  t2 := Elkies28.K28Q045.datum181.translatedRoot
  exponent := Elkies28.K28Q045.datum179.exponent
  root0 := Elkies28.K28Q045.datum179.root
  root1 := Elkies28.K28Q045.datum180.root
  root2 := Elkies28.K28Q045.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139586)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35596, by decide⟩ ⟨35597, by decide⟩ ⟨35598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139586) = [(35596, 2), (35597, 2), (35598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum179 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum180 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum181 ∈ Elkies28.K28C177.rawData := by simp [Elkies28.K28C177.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum179 (mem177 Elkies28.K28Q045.datum179 hm0) ⟨35596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum180 (mem177 Elkies28.K28Q045.datum180 hm1) ⟨35597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum181 (mem177 Elkies28.K28Q045.datum181 hm2) ⟨35598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139586

namespace Row139587
local instance : Fact (Nat.Prime 423853) := ⟨Elkies28.K28Q045.datum190.prime⟩
noncomputable def split : SplitData 423853 where
  t0 := Elkies28.K28Q045.datum190.translatedRoot
  t1 := Elkies28.K28Q045.datum191.translatedRoot
  t2 := Elkies28.K28Q045.datum192.translatedRoot
  exponent := Elkies28.K28Q045.datum190.exponent
  root0 := Elkies28.K28Q045.datum190.root
  root1 := Elkies28.K28Q045.datum191.root
  root2 := Elkies28.K28Q045.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139587)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35607, by decide⟩ ⟨35608, by decide⟩ ⟨35609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139587) = [(35607, 2), (35608, 2), (35609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum190 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum191 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum192 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum190 (mem178 Elkies28.K28Q045.datum190 hm0) ⟨35607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum191 (mem178 Elkies28.K28Q045.datum191 hm1) ⟨35608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum192 (mem178 Elkies28.K28Q045.datum192 hm2) ⟨35609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139587

namespace Row139588
local instance : Fact (Nat.Prime 423869) := ⟨Elkies28.K28Q045.datum193.prime⟩
noncomputable def split : SplitData 423869 where
  t0 := Elkies28.K28Q045.datum193.translatedRoot
  t1 := Elkies28.K28Q045.datum194.translatedRoot
  t2 := Elkies28.K28Q045.datum195.translatedRoot
  exponent := Elkies28.K28Q045.datum193.exponent
  root0 := Elkies28.K28Q045.datum193.root
  root1 := Elkies28.K28Q045.datum194.root
  root2 := Elkies28.K28Q045.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139588)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35610, by decide⟩ ⟨35611, by decide⟩ ⟨35612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139588) = [(35610, 2), (35611, 2), (35612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum193 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum194 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum195 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum193 (mem178 Elkies28.K28Q045.datum193 hm0) ⟨35610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum194 (mem178 Elkies28.K28Q045.datum194 hm1) ⟨35611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum195 (mem178 Elkies28.K28Q045.datum195 hm2) ⟨35612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139588

namespace Row139589
local instance : Fact (Nat.Prime 423887) := ⟨Elkies28.K28Q045.datum197.prime⟩
noncomputable def split : SplitData 423887 where
  t0 := Elkies28.K28Q045.datum197.translatedRoot
  t1 := Elkies28.K28Q045.datum198.translatedRoot
  t2 := Elkies28.K28Q045.datum199.translatedRoot
  exponent := Elkies28.K28Q045.datum197.exponent
  root0 := Elkies28.K28Q045.datum197.root
  root1 := Elkies28.K28Q045.datum198.root
  root2 := Elkies28.K28Q045.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139589)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35614, by decide⟩ ⟨35615, by decide⟩ ⟨35616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139589) = [(35614, 2), (35615, 2), (35616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum197 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum198 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum199 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum197 (mem178 Elkies28.K28Q045.datum197 hm0) ⟨35614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum198 (mem178 Elkies28.K28Q045.datum198 hm1) ⟨35615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum199 (mem178 Elkies28.K28Q045.datum199 hm2) ⟨35616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139589

namespace Row139590
local instance : Fact (Nat.Prime 423961) := ⟨Elkies28.K28Q045.datum201.prime⟩
noncomputable def split : SplitData 423961 where
  t0 := Elkies28.K28Q045.datum201.translatedRoot
  t1 := Elkies28.K28Q045.datum202.translatedRoot
  t2 := Elkies28.K28Q045.datum203.translatedRoot
  exponent := Elkies28.K28Q045.datum201.exponent
  root0 := Elkies28.K28Q045.datum201.root
  root1 := Elkies28.K28Q045.datum202.root
  root2 := Elkies28.K28Q045.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139590)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35618, by decide⟩ ⟨35619, by decide⟩ ⟨35620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139590) = [(35618, 2), (35619, 2), (35620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum201 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum202 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum203 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum201 (mem178 Elkies28.K28Q045.datum201 hm0) ⟨35618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum202 (mem178 Elkies28.K28Q045.datum202 hm1) ⟨35619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum203 (mem178 Elkies28.K28Q045.datum203 hm2) ⟨35620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139590

namespace Row139591
local instance : Fact (Nat.Prime 423989) := ⟨Elkies28.K28Q045.datum205.prime⟩
noncomputable def split : SplitData 423989 where
  t0 := Elkies28.K28Q045.datum205.translatedRoot
  t1 := Elkies28.K28Q045.datum206.translatedRoot
  t2 := Elkies28.K28Q045.datum207.translatedRoot
  exponent := Elkies28.K28Q045.datum205.exponent
  root0 := Elkies28.K28Q045.datum205.root
  root1 := Elkies28.K28Q045.datum206.root
  root2 := Elkies28.K28Q045.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139591)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35622, by decide⟩ ⟨35623, by decide⟩ ⟨35624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139591) = [(35622, 2), (35623, 2), (35624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum205 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum206 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum207 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum205 (mem178 Elkies28.K28Q045.datum205 hm0) ⟨35622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum206 (mem178 Elkies28.K28Q045.datum206 hm1) ⟨35623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum207 (mem178 Elkies28.K28Q045.datum207 hm2) ⟨35624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139591

namespace Row139592
local instance : Fact (Nat.Prime 424007) := ⟨Elkies28.K28Q045.datum208.prime⟩
noncomputable def split : SplitData 424007 where
  t0 := Elkies28.K28Q045.datum208.translatedRoot
  t1 := Elkies28.K28Q045.datum209.translatedRoot
  t2 := Elkies28.K28Q045.datum210.translatedRoot
  exponent := Elkies28.K28Q045.datum208.exponent
  root0 := Elkies28.K28Q045.datum208.root
  root1 := Elkies28.K28Q045.datum209.root
  root2 := Elkies28.K28Q045.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139592)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35625, by decide⟩ ⟨35626, by decide⟩ ⟨35627, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139592) = [(35625, 2), (35626, 2), (35627, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum208 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum209 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum210 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum208 (mem178 Elkies28.K28Q045.datum208 hm0) ⟨35625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum209 (mem178 Elkies28.K28Q045.datum209 hm1) ⟨35626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum210 (mem178 Elkies28.K28Q045.datum210 hm2) ⟨35627, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139592

namespace Row139593
local instance : Fact (Nat.Prime 424199) := ⟨Elkies28.K28Q045.datum220.prime⟩
noncomputable def split : SplitData 424199 where
  t0 := Elkies28.K28Q045.datum220.translatedRoot
  t1 := Elkies28.K28Q045.datum221.translatedRoot
  t2 := Elkies28.K28Q045.datum222.translatedRoot
  exponent := Elkies28.K28Q045.datum220.exponent
  root0 := Elkies28.K28Q045.datum220.root
  root1 := Elkies28.K28Q045.datum221.root
  root2 := Elkies28.K28Q045.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139593)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35637, by decide⟩ ⟨35638, by decide⟩ ⟨35639, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139593) = [(35637, 2), (35638, 2), (35639, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum220 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum221 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum222 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum220 (mem178 Elkies28.K28Q045.datum220 hm0) ⟨35637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum221 (mem178 Elkies28.K28Q045.datum221 hm1) ⟨35638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum222 (mem178 Elkies28.K28Q045.datum222 hm2) ⟨35639, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139593

namespace Row139594
local instance : Fact (Nat.Prime 424243) := ⟨Elkies28.K28Q045.datum224.prime⟩
noncomputable def split : SplitData 424243 where
  t0 := Elkies28.K28Q045.datum224.translatedRoot
  t1 := Elkies28.K28Q045.datum225.translatedRoot
  t2 := Elkies28.K28Q045.datum226.translatedRoot
  exponent := Elkies28.K28Q045.datum224.exponent
  root0 := Elkies28.K28Q045.datum224.root
  root1 := Elkies28.K28Q045.datum225.root
  root2 := Elkies28.K28Q045.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139594)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35641, by decide⟩ ⟨35642, by decide⟩ ⟨35643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139594) = [(35641, 2), (35642, 2), (35643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum224 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum225 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum226 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum224 (mem178 Elkies28.K28Q045.datum224 hm0) ⟨35641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum225 (mem178 Elkies28.K28Q045.datum225 hm1) ⟨35642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum226 (mem178 Elkies28.K28Q045.datum226 hm2) ⟨35643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139594

namespace Row139595
local instance : Fact (Nat.Prime 424267) := ⟨Elkies28.K28Q045.datum228.prime⟩
noncomputable def split : SplitData 424267 where
  t0 := Elkies28.K28Q045.datum228.translatedRoot
  t1 := Elkies28.K28Q045.datum229.translatedRoot
  t2 := Elkies28.K28Q045.datum230.translatedRoot
  exponent := Elkies28.K28Q045.datum228.exponent
  root0 := Elkies28.K28Q045.datum228.root
  root1 := Elkies28.K28Q045.datum229.root
  root2 := Elkies28.K28Q045.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139595)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35645, by decide⟩ ⟨35646, by decide⟩ ⟨35647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139595) = [(35645, 2), (35646, 2), (35647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum228 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum229 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum230 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum228 (mem178 Elkies28.K28Q045.datum228 hm0) ⟨35645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum229 (mem178 Elkies28.K28Q045.datum229 hm1) ⟨35646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum230 (mem178 Elkies28.K28Q045.datum230 hm2) ⟨35647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139595

namespace Row139596
local instance : Fact (Nat.Prime 424339) := ⟨Elkies28.K28Q045.datum235.prime⟩
noncomputable def split : SplitData 424339 where
  t0 := Elkies28.K28Q045.datum235.translatedRoot
  t1 := Elkies28.K28Q045.datum236.translatedRoot
  t2 := Elkies28.K28Q045.datum237.translatedRoot
  exponent := Elkies28.K28Q045.datum235.exponent
  root0 := Elkies28.K28Q045.datum235.root
  root1 := Elkies28.K28Q045.datum236.root
  root2 := Elkies28.K28Q045.datum237.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139596)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35652, by decide⟩ ⟨35653, by decide⟩ ⟨35654, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139596) = [(35652, 2), (35653, 2), (35654, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum235 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum236 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum237 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum235 (mem178 Elkies28.K28Q045.datum235 hm0) ⟨35652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum236 (mem178 Elkies28.K28Q045.datum236 hm1) ⟨35653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum237 (mem178 Elkies28.K28Q045.datum237 hm2) ⟨35654, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139596

namespace Row139597
local instance : Fact (Nat.Prime 424471) := ⟨Elkies28.K28Q045.datum243.prime⟩
noncomputable def split : SplitData 424471 where
  t0 := Elkies28.K28Q045.datum243.translatedRoot
  t1 := Elkies28.K28Q045.datum244.translatedRoot
  t2 := Elkies28.K28Q045.datum245.translatedRoot
  exponent := Elkies28.K28Q045.datum243.exponent
  root0 := Elkies28.K28Q045.datum243.root
  root1 := Elkies28.K28Q045.datum244.root
  root2 := Elkies28.K28Q045.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139597)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35660, by decide⟩ ⟨35661, by decide⟩ ⟨35662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139597) = [(35660, 2), (35661, 2), (35662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum243 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum244 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum245 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum243 (mem178 Elkies28.K28Q045.datum243 hm0) ⟨35660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum244 (mem178 Elkies28.K28Q045.datum244 hm1) ⟨35661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum245 (mem178 Elkies28.K28Q045.datum245 hm2) ⟨35662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139597

namespace Row139598
local instance : Fact (Nat.Prime 424547) := ⟨Elkies28.K28Q045.datum249.prime⟩
noncomputable def split : SplitData 424547 where
  t0 := Elkies28.K28Q045.datum249.translatedRoot
  t1 := Elkies28.K28Q045.datum250.translatedRoot
  t2 := Elkies28.K28Q045.datum251.translatedRoot
  exponent := Elkies28.K28Q045.datum249.exponent
  root0 := Elkies28.K28Q045.datum249.root
  root1 := Elkies28.K28Q045.datum250.root
  root2 := Elkies28.K28Q045.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139598)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35666, by decide⟩ ⟨35667, by decide⟩ ⟨35668, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139598) = [(35666, 2), (35667, 2), (35668, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum249 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum250 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum251 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum249 (mem178 Elkies28.K28Q045.datum249 hm0) ⟨35666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum250 (mem178 Elkies28.K28Q045.datum250 hm1) ⟨35667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum251 (mem178 Elkies28.K28Q045.datum251 hm2) ⟨35668, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139598

namespace Row139599
local instance : Fact (Nat.Prime 424549) := ⟨Elkies28.K28Q045.datum252.prime⟩
noncomputable def split : SplitData 424549 where
  t0 := Elkies28.K28Q045.datum252.translatedRoot
  t1 := Elkies28.K28Q045.datum253.translatedRoot
  t2 := Elkies28.K28Q045.datum254.translatedRoot
  exponent := Elkies28.K28Q045.datum252.exponent
  root0 := Elkies28.K28Q045.datum252.root
  root1 := Elkies28.K28Q045.datum253.root
  root2 := Elkies28.K28Q045.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139599)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35669, by decide⟩ ⟨35670, by decide⟩ ⟨35671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139599) = [(35669, 2), (35670, 2), (35671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum252 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum253 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum254 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum252 (mem178 Elkies28.K28Q045.datum252 hm0) ⟨35669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum253 (mem178 Elkies28.K28Q045.datum253 hm1) ⟨35670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum254 (mem178 Elkies28.K28Q045.datum254 hm2) ⟨35671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139599

namespace Row139600
local instance : Fact (Nat.Prime 424577) := ⟨Elkies28.K28Q045.datum256.prime⟩
noncomputable def split : SplitData 424577 where
  t0 := Elkies28.K28Q045.datum256.translatedRoot
  t1 := Elkies28.K28Q045.datum257.translatedRoot
  t2 := Elkies28.K28Q045.datum258.translatedRoot
  exponent := Elkies28.K28Q045.datum256.exponent
  root0 := Elkies28.K28Q045.datum256.root
  root1 := Elkies28.K28Q045.datum257.root
  root2 := Elkies28.K28Q045.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139600)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35673, by decide⟩ ⟨35674, by decide⟩ ⟨35675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139600) = [(35673, 2), (35674, 2), (35675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum256 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum257 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum258 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum256 (mem178 Elkies28.K28Q045.datum256 hm0) ⟨35673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum257 (mem178 Elkies28.K28Q045.datum257 hm1) ⟨35674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum258 (mem178 Elkies28.K28Q045.datum258 hm2) ⟨35675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139600

namespace Row139601
local instance : Fact (Nat.Prime 424597) := ⟨Elkies28.K28Q045.datum259.prime⟩
noncomputable def split : SplitData 424597 where
  t0 := Elkies28.K28Q045.datum259.translatedRoot
  t1 := Elkies28.K28Q045.datum260.translatedRoot
  t2 := Elkies28.K28Q045.datum261.translatedRoot
  exponent := Elkies28.K28Q045.datum259.exponent
  root0 := Elkies28.K28Q045.datum259.root
  root1 := Elkies28.K28Q045.datum260.root
  root2 := Elkies28.K28Q045.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139601)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35676, by decide⟩ ⟨35677, by decide⟩ ⟨35678, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139601) = [(35676, 2), (35677, 2), (35678, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum259 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum260 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum261 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum259 (mem178 Elkies28.K28Q045.datum259 hm0) ⟨35676, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum260 (mem178 Elkies28.K28Q045.datum260 hm1) ⟨35677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum261 (mem178 Elkies28.K28Q045.datum261 hm2) ⟨35678, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139601

namespace Row139602
local instance : Fact (Nat.Prime 424811) := ⟨Elkies28.K28Q045.datum271.prime⟩
noncomputable def split : SplitData 424811 where
  t0 := Elkies28.K28Q045.datum271.translatedRoot
  t1 := Elkies28.K28Q045.datum272.translatedRoot
  t2 := Elkies28.K28Q045.datum273.translatedRoot
  exponent := Elkies28.K28Q045.datum271.exponent
  root0 := Elkies28.K28Q045.datum271.root
  root1 := Elkies28.K28Q045.datum272.root
  root2 := Elkies28.K28Q045.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139602)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35688, by decide⟩ ⟨35689, by decide⟩ ⟨35690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139602) = [(35688, 2), (35689, 2), (35690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum271 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum272 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum273 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum271 (mem178 Elkies28.K28Q045.datum271 hm0) ⟨35688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum272 (mem178 Elkies28.K28Q045.datum272 hm1) ⟨35689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum273 (mem178 Elkies28.K28Q045.datum273 hm2) ⟨35690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139602

namespace Row139603
local instance : Fact (Nat.Prime 424817) := ⟨Elkies28.K28Q045.datum274.prime⟩
noncomputable def split : SplitData 424817 where
  t0 := Elkies28.K28Q045.datum274.translatedRoot
  t1 := Elkies28.K28Q045.datum275.translatedRoot
  t2 := Elkies28.K28Q045.datum276.translatedRoot
  exponent := Elkies28.K28Q045.datum274.exponent
  root0 := Elkies28.K28Q045.datum274.root
  root1 := Elkies28.K28Q045.datum275.root
  root2 := Elkies28.K28Q045.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139603)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35691, by decide⟩ ⟨35692, by decide⟩ ⟨35693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139603) = [(35691, 2), (35692, 2), (35693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum274 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum275 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum276 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum274 (mem178 Elkies28.K28Q045.datum274 hm0) ⟨35691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum275 (mem178 Elkies28.K28Q045.datum275 hm1) ⟨35692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum276 (mem178 Elkies28.K28Q045.datum276 hm2) ⟨35693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139603

namespace Row139604
local instance : Fact (Nat.Prime 424843) := ⟨Elkies28.K28Q045.datum279.prime⟩
noncomputable def split : SplitData 424843 where
  t0 := Elkies28.K28Q045.datum279.translatedRoot
  t1 := Elkies28.K28Q045.datum280.translatedRoot
  t2 := Elkies28.K28Q045.datum281.translatedRoot
  exponent := Elkies28.K28Q045.datum279.exponent
  root0 := Elkies28.K28Q045.datum279.root
  root1 := Elkies28.K28Q045.datum280.root
  root2 := Elkies28.K28Q045.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139604)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35696, by decide⟩ ⟨35697, by decide⟩ ⟨35698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139604) = [(35696, 2), (35697, 2), (35698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum279 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum280 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum281 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum279 (mem178 Elkies28.K28Q045.datum279 hm0) ⟨35696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum280 (mem178 Elkies28.K28Q045.datum280 hm1) ⟨35697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum281 (mem178 Elkies28.K28Q045.datum281 hm2) ⟨35698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139604

namespace Row139605
local instance : Fact (Nat.Prime 424849) := ⟨Elkies28.K28Q045.datum282.prime⟩
noncomputable def split : SplitData 424849 where
  t0 := Elkies28.K28Q045.datum282.translatedRoot
  t1 := Elkies28.K28Q045.datum283.translatedRoot
  t2 := Elkies28.K28Q045.datum284.translatedRoot
  exponent := Elkies28.K28Q045.datum282.exponent
  root0 := Elkies28.K28Q045.datum282.root
  root1 := Elkies28.K28Q045.datum283.root
  root2 := Elkies28.K28Q045.datum284.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139605)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35699, by decide⟩ ⟨35700, by decide⟩ ⟨35701, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139605) = [(35699, 2), (35700, 2), (35701, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum282 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum283 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum284 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum282 (mem178 Elkies28.K28Q045.datum282 hm0) ⟨35699, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum283 (mem178 Elkies28.K28Q045.datum283 hm1) ⟨35700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum284 (mem178 Elkies28.K28Q045.datum284 hm2) ⟨35701, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139605

namespace Row139606
local instance : Fact (Nat.Prime 424867) := ⟨Elkies28.K28Q045.datum286.prime⟩
noncomputable def split : SplitData 424867 where
  t0 := Elkies28.K28Q045.datum286.translatedRoot
  t1 := Elkies28.K28Q045.datum287.translatedRoot
  t2 := Elkies28.K28Q045.datum288.translatedRoot
  exponent := Elkies28.K28Q045.datum286.exponent
  root0 := Elkies28.K28Q045.datum286.root
  root1 := Elkies28.K28Q045.datum287.root
  root2 := Elkies28.K28Q045.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139606)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35703, by decide⟩ ⟨35704, by decide⟩ ⟨35705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139606) = [(35703, 2), (35704, 2), (35705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum286 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum287 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum288 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum286 (mem178 Elkies28.K28Q045.datum286 hm0) ⟨35703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum287 (mem178 Elkies28.K28Q045.datum287 hm1) ⟨35704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum288 (mem178 Elkies28.K28Q045.datum288 hm2) ⟨35705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139606

namespace Row139607
local instance : Fact (Nat.Prime 424961) := ⟨Elkies28.K28Q045.datum291.prime⟩
noncomputable def split : SplitData 424961 where
  t0 := Elkies28.K28Q045.datum291.translatedRoot
  t1 := Elkies28.K28Q045.datum292.translatedRoot
  t2 := Elkies28.K28Q045.datum293.translatedRoot
  exponent := Elkies28.K28Q045.datum291.exponent
  root0 := Elkies28.K28Q045.datum291.root
  root1 := Elkies28.K28Q045.datum292.root
  root2 := Elkies28.K28Q045.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139607)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35708, by decide⟩ ⟨35709, by decide⟩ ⟨35710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139607) = [(35708, 2), (35709, 2), (35710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum291 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum292 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum293 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum291 (mem178 Elkies28.K28Q045.datum291 hm0) ⟨35708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum292 (mem178 Elkies28.K28Q045.datum292 hm1) ⟨35709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum293 (mem178 Elkies28.K28Q045.datum293 hm2) ⟨35710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139607

namespace Row139608
local instance : Fact (Nat.Prime 425147) := ⟨Elkies28.K28Q045.datum303.prime⟩
noncomputable def split : SplitData 425147 where
  t0 := Elkies28.K28Q045.datum303.translatedRoot
  t1 := Elkies28.K28Q045.datum304.translatedRoot
  t2 := Elkies28.K28Q045.datum305.translatedRoot
  exponent := Elkies28.K28Q045.datum303.exponent
  root0 := Elkies28.K28Q045.datum303.root
  root1 := Elkies28.K28Q045.datum304.root
  root2 := Elkies28.K28Q045.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139608)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35720, by decide⟩ ⟨35721, by decide⟩ ⟨35722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139608) = [(35720, 2), (35721, 2), (35722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum303 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum304 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum305 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum303 (mem178 Elkies28.K28Q045.datum303 hm0) ⟨35720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum304 (mem178 Elkies28.K28Q045.datum304 hm1) ⟨35721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum305 (mem178 Elkies28.K28Q045.datum305 hm2) ⟨35722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139608

namespace Row139609
local instance : Fact (Nat.Prime 425197) := ⟨Elkies28.K28Q045.datum307.prime⟩
noncomputable def split : SplitData 425197 where
  t0 := Elkies28.K28Q045.datum307.translatedRoot
  t1 := Elkies28.K28Q045.datum308.translatedRoot
  t2 := Elkies28.K28Q045.datum309.translatedRoot
  exponent := Elkies28.K28Q045.datum307.exponent
  root0 := Elkies28.K28Q045.datum307.root
  root1 := Elkies28.K28Q045.datum308.root
  root2 := Elkies28.K28Q045.datum309.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139609)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35724, by decide⟩ ⟨35725, by decide⟩ ⟨35726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139609) = [(35724, 2), (35725, 2), (35726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum307 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum308 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum309 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum307 (mem178 Elkies28.K28Q045.datum307 hm0) ⟨35724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum308 (mem178 Elkies28.K28Q045.datum308 hm1) ⟨35725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum309 (mem178 Elkies28.K28Q045.datum309 hm2) ⟨35726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139609

namespace Row139610
local instance : Fact (Nat.Prime 425273) := ⟨Elkies28.K28Q045.datum313.prime⟩
noncomputable def split : SplitData 425273 where
  t0 := Elkies28.K28Q045.datum313.translatedRoot
  t1 := Elkies28.K28Q045.datum314.translatedRoot
  t2 := Elkies28.K28Q045.datum315.translatedRoot
  exponent := Elkies28.K28Q045.datum313.exponent
  root0 := Elkies28.K28Q045.datum313.root
  root1 := Elkies28.K28Q045.datum314.root
  root2 := Elkies28.K28Q045.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139610)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35730, by decide⟩ ⟨35731, by decide⟩ ⟨35732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139610) = [(35730, 2), (35731, 2), (35732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum313 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum314 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum315 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum313 (mem178 Elkies28.K28Q045.datum313 hm0) ⟨35730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum314 (mem178 Elkies28.K28Q045.datum314 hm1) ⟨35731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum315 (mem178 Elkies28.K28Q045.datum315 hm2) ⟨35732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139610

namespace Row139611
local instance : Fact (Nat.Prime 425291) := ⟨Elkies28.K28Q045.datum318.prime⟩
noncomputable def split : SplitData 425291 where
  t0 := Elkies28.K28Q045.datum318.translatedRoot
  t1 := Elkies28.K28Q045.datum319.translatedRoot
  t2 := Elkies28.K28Q045.datum320.translatedRoot
  exponent := Elkies28.K28Q045.datum318.exponent
  root0 := Elkies28.K28Q045.datum318.root
  root1 := Elkies28.K28Q045.datum319.root
  root2 := Elkies28.K28Q045.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139611)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35735, by decide⟩ ⟨35736, by decide⟩ ⟨35737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139611) = [(35735, 2), (35736, 2), (35737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum318 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum319 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum320 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum318 (mem178 Elkies28.K28Q045.datum318 hm0) ⟨35735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum319 (mem178 Elkies28.K28Q045.datum319 hm1) ⟨35736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum320 (mem178 Elkies28.K28Q045.datum320 hm2) ⟨35737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139611

namespace Row139612
local instance : Fact (Nat.Prime 425317) := ⟨Elkies28.K28Q045.datum323.prime⟩
noncomputable def split : SplitData 425317 where
  t0 := Elkies28.K28Q045.datum323.translatedRoot
  t1 := Elkies28.K28Q045.datum324.translatedRoot
  t2 := Elkies28.K28Q045.datum325.translatedRoot
  exponent := Elkies28.K28Q045.datum323.exponent
  root0 := Elkies28.K28Q045.datum323.root
  root1 := Elkies28.K28Q045.datum324.root
  root2 := Elkies28.K28Q045.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139612)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35740, by decide⟩ ⟨35741, by decide⟩ ⟨35742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139612) = [(35740, 2), (35741, 2), (35742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum323 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum324 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum325 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum323 (mem178 Elkies28.K28Q045.datum323 hm0) ⟨35740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum324 (mem178 Elkies28.K28Q045.datum324 hm1) ⟨35741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum325 (mem178 Elkies28.K28Q045.datum325 hm2) ⟨35742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139612

namespace Row139613
local instance : Fact (Nat.Prime 425329) := ⟨Elkies28.K28Q045.datum326.prime⟩
noncomputable def split : SplitData 425329 where
  t0 := Elkies28.K28Q045.datum326.translatedRoot
  t1 := Elkies28.K28Q045.datum327.translatedRoot
  t2 := Elkies28.K28Q045.datum328.translatedRoot
  exponent := Elkies28.K28Q045.datum326.exponent
  root0 := Elkies28.K28Q045.datum326.root
  root1 := Elkies28.K28Q045.datum327.root
  root2 := Elkies28.K28Q045.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139613)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35743, by decide⟩ ⟨35744, by decide⟩ ⟨35745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139613) = [(35743, 2), (35744, 2), (35745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum326 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum327 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum328 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum326 (mem178 Elkies28.K28Q045.datum326 hm0) ⟨35743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum327 (mem178 Elkies28.K28Q045.datum327 hm1) ⟨35744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum328 (mem178 Elkies28.K28Q045.datum328 hm2) ⟨35745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139613

namespace Row139614
local instance : Fact (Nat.Prime 425393) := ⟨Elkies28.K28Q045.datum332.prime⟩
noncomputable def split : SplitData 425393 where
  t0 := Elkies28.K28Q045.datum332.translatedRoot
  t1 := Elkies28.K28Q045.datum333.translatedRoot
  t2 := Elkies28.K28Q045.datum334.translatedRoot
  exponent := Elkies28.K28Q045.datum332.exponent
  root0 := Elkies28.K28Q045.datum332.root
  root1 := Elkies28.K28Q045.datum333.root
  root2 := Elkies28.K28Q045.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139614)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35749, by decide⟩ ⟨35750, by decide⟩ ⟨35751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139614) = [(35749, 2), (35750, 2), (35751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum332 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum333 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum334 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum332 (mem178 Elkies28.K28Q045.datum332 hm0) ⟨35749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum333 (mem178 Elkies28.K28Q045.datum333 hm1) ⟨35750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum334 (mem178 Elkies28.K28Q045.datum334 hm2) ⟨35751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139614

namespace Row139615
local instance : Fact (Nat.Prime 425417) := ⟨Elkies28.K28Q045.datum335.prime⟩
noncomputable def split : SplitData 425417 where
  t0 := Elkies28.K28Q045.datum335.translatedRoot
  t1 := Elkies28.K28Q045.datum336.translatedRoot
  t2 := Elkies28.K28Q045.datum337.translatedRoot
  exponent := Elkies28.K28Q045.datum335.exponent
  root0 := Elkies28.K28Q045.datum335.root
  root1 := Elkies28.K28Q045.datum336.root
  root2 := Elkies28.K28Q045.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139615)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35752, by decide⟩ ⟨35753, by decide⟩ ⟨35754, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139615) = [(35752, 2), (35753, 2), (35754, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum335 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum336 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum337 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum335 (mem178 Elkies28.K28Q045.datum335 hm0) ⟨35752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum336 (mem178 Elkies28.K28Q045.datum336 hm1) ⟨35753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum337 (mem178 Elkies28.K28Q045.datum337 hm2) ⟨35754, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139615

namespace Row139616
local instance : Fact (Nat.Prime 425473) := ⟨Elkies28.K28Q045.datum342.prime⟩
noncomputable def split : SplitData 425473 where
  t0 := Elkies28.K28Q045.datum342.translatedRoot
  t1 := Elkies28.K28Q045.datum343.translatedRoot
  t2 := Elkies28.K28Q045.datum344.translatedRoot
  exponent := Elkies28.K28Q045.datum342.exponent
  root0 := Elkies28.K28Q045.datum342.root
  root1 := Elkies28.K28Q045.datum343.root
  root2 := Elkies28.K28Q045.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139616)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35759, by decide⟩ ⟨35760, by decide⟩ ⟨35761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139616) = [(35759, 2), (35760, 2), (35761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum342 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum343 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum344 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum342 (mem178 Elkies28.K28Q045.datum342 hm0) ⟨35759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum343 (mem178 Elkies28.K28Q045.datum343 hm1) ⟨35760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum344 (mem178 Elkies28.K28Q045.datum344 hm2) ⟨35761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139616

namespace Row139617
local instance : Fact (Nat.Prime 425533) := ⟨Elkies28.K28Q045.datum348.prime⟩
noncomputable def split : SplitData 425533 where
  t0 := Elkies28.K28Q045.datum348.translatedRoot
  t1 := Elkies28.K28Q045.datum349.translatedRoot
  t2 := Elkies28.K28Q045.datum350.translatedRoot
  exponent := Elkies28.K28Q045.datum348.exponent
  root0 := Elkies28.K28Q045.datum348.root
  root1 := Elkies28.K28Q045.datum349.root
  root2 := Elkies28.K28Q045.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139617)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35765, by decide⟩ ⟨35766, by decide⟩ ⟨35767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139617) = [(35765, 2), (35766, 2), (35767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum348 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum349 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum350 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum348 (mem178 Elkies28.K28Q045.datum348 hm0) ⟨35765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum349 (mem178 Elkies28.K28Q045.datum349 hm1) ⟨35766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum350 (mem178 Elkies28.K28Q045.datum350 hm2) ⟨35767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139617

namespace Row139618
local instance : Fact (Nat.Prime 425713) := ⟨Elkies28.K28Q045.datum355.prime⟩
noncomputable def split : SplitData 425713 where
  t0 := Elkies28.K28Q045.datum355.translatedRoot
  t1 := Elkies28.K28Q045.datum356.translatedRoot
  t2 := Elkies28.K28Q045.datum357.translatedRoot
  exponent := Elkies28.K28Q045.datum355.exponent
  root0 := Elkies28.K28Q045.datum355.root
  root1 := Elkies28.K28Q045.datum356.root
  root2 := Elkies28.K28Q045.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139618)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35772, by decide⟩ ⟨35773, by decide⟩ ⟨35774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139618) = [(35772, 2), (35773, 2), (35774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum355 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum356 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum357 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum355 (mem178 Elkies28.K28Q045.datum355 hm0) ⟨35772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum356 (mem178 Elkies28.K28Q045.datum356 hm1) ⟨35773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum357 (mem178 Elkies28.K28Q045.datum357 hm2) ⟨35774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139618

namespace Row139619
local instance : Fact (Nat.Prime 425801) := ⟨Elkies28.K28Q045.datum361.prime⟩
noncomputable def split : SplitData 425801 where
  t0 := Elkies28.K28Q045.datum361.translatedRoot
  t1 := Elkies28.K28Q045.datum362.translatedRoot
  t2 := Elkies28.K28Q045.datum363.translatedRoot
  exponent := Elkies28.K28Q045.datum361.exponent
  root0 := Elkies28.K28Q045.datum361.root
  root1 := Elkies28.K28Q045.datum362.root
  root2 := Elkies28.K28Q045.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139619)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35778, by decide⟩ ⟨35779, by decide⟩ ⟨35780, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139619) = [(35778, 2), (35779, 2), (35780, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum361 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum362 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum363 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum361 (mem178 Elkies28.K28Q045.datum361 hm0) ⟨35778, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum362 (mem178 Elkies28.K28Q045.datum362 hm1) ⟨35779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum363 (mem178 Elkies28.K28Q045.datum363 hm2) ⟨35780, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139619

namespace Row139620
local instance : Fact (Nat.Prime 425879) := ⟨Elkies28.K28Q045.datum368.prime⟩
noncomputable def split : SplitData 425879 where
  t0 := Elkies28.K28Q045.datum368.translatedRoot
  t1 := Elkies28.K28Q045.datum369.translatedRoot
  t2 := Elkies28.K28Q045.datum370.translatedRoot
  exponent := Elkies28.K28Q045.datum368.exponent
  root0 := Elkies28.K28Q045.datum368.root
  root1 := Elkies28.K28Q045.datum369.root
  root2 := Elkies28.K28Q045.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139620)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35785, by decide⟩ ⟨35786, by decide⟩ ⟨35787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139620) = [(35785, 2), (35786, 2), (35787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum368 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum369 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum370 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum368 (mem178 Elkies28.K28Q045.datum368 hm0) ⟨35785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum369 (mem178 Elkies28.K28Q045.datum369 hm1) ⟨35786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum370 (mem178 Elkies28.K28Q045.datum370 hm2) ⟨35787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139620

namespace Row139621
local instance : Fact (Nat.Prime 425903) := ⟨Elkies28.K28Q045.datum372.prime⟩
noncomputable def split : SplitData 425903 where
  t0 := Elkies28.K28Q045.datum372.translatedRoot
  t1 := Elkies28.K28Q045.datum373.translatedRoot
  t2 := Elkies28.K28Q045.datum374.translatedRoot
  exponent := Elkies28.K28Q045.datum372.exponent
  root0 := Elkies28.K28Q045.datum372.root
  root1 := Elkies28.K28Q045.datum373.root
  root2 := Elkies28.K28Q045.datum374.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139621)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35789, by decide⟩ ⟨35790, by decide⟩ ⟨35791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139621) = [(35789, 2), (35790, 2), (35791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum372 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum373 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum374 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum372 (mem178 Elkies28.K28Q045.datum372 hm0) ⟨35789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum373 (mem178 Elkies28.K28Q045.datum373 hm1) ⟨35790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum374 (mem178 Elkies28.K28Q045.datum374 hm2) ⟨35791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139621

namespace Row139622
local instance : Fact (Nat.Prime 425977) := ⟨Elkies28.K28Q045.datum378.prime⟩
noncomputable def split : SplitData 425977 where
  t0 := Elkies28.K28Q045.datum378.translatedRoot
  t1 := Elkies28.K28Q045.datum379.translatedRoot
  t2 := Elkies28.K28Q045.datum380.translatedRoot
  exponent := Elkies28.K28Q045.datum378.exponent
  root0 := Elkies28.K28Q045.datum378.root
  root1 := Elkies28.K28Q045.datum379.root
  root2 := Elkies28.K28Q045.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139622)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35795, by decide⟩ ⟨35796, by decide⟩ ⟨35797, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139622) = [(35795, 2), (35796, 2), (35797, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum378 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum379 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum380 ∈ Elkies28.K28C178.rawData := by simp [Elkies28.K28C178.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum378 (mem178 Elkies28.K28Q045.datum378 hm0) ⟨35795, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum379 (mem178 Elkies28.K28Q045.datum379 hm1) ⟨35796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum380 (mem178 Elkies28.K28Q045.datum380 hm2) ⟨35797, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139622

namespace Row139623
local instance : Fact (Nat.Prime 426077) := ⟨Elkies28.K28Q045.datum384.prime⟩
noncomputable def split : SplitData 426077 where
  t0 := Elkies28.K28Q045.datum384.translatedRoot
  t1 := Elkies28.K28Q045.datum385.translatedRoot
  t2 := Elkies28.K28Q045.datum386.translatedRoot
  exponent := Elkies28.K28Q045.datum384.exponent
  root0 := Elkies28.K28Q045.datum384.root
  root1 := Elkies28.K28Q045.datum385.root
  root2 := Elkies28.K28Q045.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139623)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35801, by decide⟩ ⟨35802, by decide⟩ ⟨35803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139623) = [(35801, 2), (35802, 2), (35803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum384 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum385 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum386 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum384 (mem179 Elkies28.K28Q045.datum384 hm0) ⟨35801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum385 (mem179 Elkies28.K28Q045.datum385 hm1) ⟨35802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum386 (mem179 Elkies28.K28Q045.datum386 hm2) ⟨35803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139623

namespace Row139624
local instance : Fact (Nat.Prime 426131) := ⟨Elkies28.K28Q045.datum389.prime⟩
noncomputable def split : SplitData 426131 where
  t0 := Elkies28.K28Q045.datum389.translatedRoot
  t1 := Elkies28.K28Q045.datum390.translatedRoot
  t2 := Elkies28.K28Q045.datum391.translatedRoot
  exponent := Elkies28.K28Q045.datum389.exponent
  root0 := Elkies28.K28Q045.datum389.root
  root1 := Elkies28.K28Q045.datum390.root
  root2 := Elkies28.K28Q045.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139624)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35806, by decide⟩ ⟨35807, by decide⟩ ⟨35808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139624) = [(35806, 2), (35807, 2), (35808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum389 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum390 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum391 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum389 (mem179 Elkies28.K28Q045.datum389 hm0) ⟨35806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum390 (mem179 Elkies28.K28Q045.datum390 hm1) ⟨35807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum391 (mem179 Elkies28.K28Q045.datum391 hm2) ⟨35808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139624

namespace Row139625
local instance : Fact (Nat.Prime 426193) := ⟨Elkies28.K28Q045.datum394.prime⟩
noncomputable def split : SplitData 426193 where
  t0 := Elkies28.K28Q045.datum394.translatedRoot
  t1 := Elkies28.K28Q045.datum395.translatedRoot
  t2 := Elkies28.K28Q045.datum396.translatedRoot
  exponent := Elkies28.K28Q045.datum394.exponent
  root0 := Elkies28.K28Q045.datum394.root
  root1 := Elkies28.K28Q045.datum395.root
  root2 := Elkies28.K28Q045.datum396.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139625)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35811, by decide⟩ ⟨35812, by decide⟩ ⟨35813, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139625) = [(35811, 2), (35812, 2), (35813, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum394 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum395 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum396 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum394 (mem179 Elkies28.K28Q045.datum394 hm0) ⟨35811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum395 (mem179 Elkies28.K28Q045.datum395 hm1) ⟨35812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum396 (mem179 Elkies28.K28Q045.datum396 hm2) ⟨35813, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139625

namespace Row139626
local instance : Fact (Nat.Prime 426211) := ⟨Elkies28.K28Q045.datum398.prime⟩
noncomputable def split : SplitData 426211 where
  t0 := Elkies28.K28Q045.datum398.translatedRoot
  t1 := Elkies28.K28Q045.datum399.translatedRoot
  t2 := Elkies28.K28Q046.datum000.translatedRoot
  exponent := Elkies28.K28Q045.datum398.exponent
  root0 := Elkies28.K28Q045.datum398.root
  root1 := Elkies28.K28Q045.datum399.root
  root2 := Elkies28.K28Q046.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139626)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35815, by decide⟩ ⟨35816, by decide⟩ ⟨35817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139626) = [(35815, 2), (35816, 2), (35817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum398 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q045.datum399 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum000 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q045.datum398 (mem179 Elkies28.K28Q045.datum398 hm0) ⟨35815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q045.datum399 (mem179 Elkies28.K28Q045.datum399 hm1) ⟨35816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum000 (mem179 Elkies28.K28Q046.datum000 hm2) ⟨35817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139626

namespace Row139627
local instance : Fact (Nat.Prime 426469) := ⟨Elkies28.K28Q046.datum014.prime⟩
noncomputable def split : SplitData 426469 where
  t0 := Elkies28.K28Q046.datum014.translatedRoot
  t1 := Elkies28.K28Q046.datum015.translatedRoot
  t2 := Elkies28.K28Q046.datum016.translatedRoot
  exponent := Elkies28.K28Q046.datum014.exponent
  root0 := Elkies28.K28Q046.datum014.root
  root1 := Elkies28.K28Q046.datum015.root
  root2 := Elkies28.K28Q046.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139627)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35831, by decide⟩ ⟨35832, by decide⟩ ⟨35833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139627) = [(35831, 2), (35832, 2), (35833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum014 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum015 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum016 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum014 (mem179 Elkies28.K28Q046.datum014 hm0) ⟨35831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum015 (mem179 Elkies28.K28Q046.datum015 hm1) ⟨35832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum016 (mem179 Elkies28.K28Q046.datum016 hm2) ⟨35833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139627

namespace Row139628
local instance : Fact (Nat.Prime 426553) := ⟨Elkies28.K28Q046.datum019.prime⟩
noncomputable def split : SplitData 426553 where
  t0 := Elkies28.K28Q046.datum019.translatedRoot
  t1 := Elkies28.K28Q046.datum020.translatedRoot
  t2 := Elkies28.K28Q046.datum021.translatedRoot
  exponent := Elkies28.K28Q046.datum019.exponent
  root0 := Elkies28.K28Q046.datum019.root
  root1 := Elkies28.K28Q046.datum020.root
  root2 := Elkies28.K28Q046.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139628)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35836, by decide⟩ ⟨35837, by decide⟩ ⟨35838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139628) = [(35836, 2), (35837, 2), (35838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum019 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum020 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum021 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum019 (mem179 Elkies28.K28Q046.datum019 hm0) ⟨35836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum020 (mem179 Elkies28.K28Q046.datum020 hm1) ⟨35837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum021 (mem179 Elkies28.K28Q046.datum021 hm2) ⟨35838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139628

namespace Row139629
local instance : Fact (Nat.Prime 426583) := ⟨Elkies28.K28Q046.datum023.prime⟩
noncomputable def split : SplitData 426583 where
  t0 := Elkies28.K28Q046.datum023.translatedRoot
  t1 := Elkies28.K28Q046.datum024.translatedRoot
  t2 := Elkies28.K28Q046.datum025.translatedRoot
  exponent := Elkies28.K28Q046.datum023.exponent
  root0 := Elkies28.K28Q046.datum023.root
  root1 := Elkies28.K28Q046.datum024.root
  root2 := Elkies28.K28Q046.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139629)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35840, by decide⟩ ⟨35841, by decide⟩ ⟨35842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139629) = [(35840, 2), (35841, 2), (35842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum023 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum024 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum025 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum023 (mem179 Elkies28.K28Q046.datum023 hm0) ⟨35840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum024 (mem179 Elkies28.K28Q046.datum024 hm1) ⟨35841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum025 (mem179 Elkies28.K28Q046.datum025 hm2) ⟨35842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139629

namespace Row139630
local instance : Fact (Nat.Prime 426611) := ⟨Elkies28.K28Q046.datum026.prime⟩
noncomputable def split : SplitData 426611 where
  t0 := Elkies28.K28Q046.datum026.translatedRoot
  t1 := Elkies28.K28Q046.datum027.translatedRoot
  t2 := Elkies28.K28Q046.datum028.translatedRoot
  exponent := Elkies28.K28Q046.datum026.exponent
  root0 := Elkies28.K28Q046.datum026.root
  root1 := Elkies28.K28Q046.datum027.root
  root2 := Elkies28.K28Q046.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139630)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35843, by decide⟩ ⟨35844, by decide⟩ ⟨35845, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139630) = [(35843, 2), (35844, 2), (35845, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum026 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum027 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum028 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum026 (mem179 Elkies28.K28Q046.datum026 hm0) ⟨35843, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum027 (mem179 Elkies28.K28Q046.datum027 hm1) ⟨35844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum028 (mem179 Elkies28.K28Q046.datum028 hm2) ⟨35845, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139630

namespace Row139631
local instance : Fact (Nat.Prime 426737) := ⟨Elkies28.K28Q046.datum034.prime⟩
noncomputable def split : SplitData 426737 where
  t0 := Elkies28.K28Q046.datum034.translatedRoot
  t1 := Elkies28.K28Q046.datum035.translatedRoot
  t2 := Elkies28.K28Q046.datum036.translatedRoot
  exponent := Elkies28.K28Q046.datum034.exponent
  root0 := Elkies28.K28Q046.datum034.root
  root1 := Elkies28.K28Q046.datum035.root
  root2 := Elkies28.K28Q046.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139631)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35851, by decide⟩ ⟨35852, by decide⟩ ⟨35853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139631) = [(35851, 2), (35852, 2), (35853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum034 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum035 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum036 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum034 (mem179 Elkies28.K28Q046.datum034 hm0) ⟨35851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum035 (mem179 Elkies28.K28Q046.datum035 hm1) ⟨35852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum036 (mem179 Elkies28.K28Q046.datum036 hm2) ⟨35853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139631

namespace Row139632
local instance : Fact (Nat.Prime 426859) := ⟨Elkies28.K28Q046.datum042.prime⟩
noncomputable def split : SplitData 426859 where
  t0 := Elkies28.K28Q046.datum042.translatedRoot
  t1 := Elkies28.K28Q046.datum043.translatedRoot
  t2 := Elkies28.K28Q046.datum044.translatedRoot
  exponent := Elkies28.K28Q046.datum042.exponent
  root0 := Elkies28.K28Q046.datum042.root
  root1 := Elkies28.K28Q046.datum043.root
  root2 := Elkies28.K28Q046.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139632)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35859, by decide⟩ ⟨35860, by decide⟩ ⟨35861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139632) = [(35859, 2), (35860, 2), (35861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum042 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum043 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum044 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum042 (mem179 Elkies28.K28Q046.datum042 hm0) ⟨35859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum043 (mem179 Elkies28.K28Q046.datum043 hm1) ⟨35860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum044 (mem179 Elkies28.K28Q046.datum044 hm2) ⟨35861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139632

namespace Row139633
local instance : Fact (Nat.Prime 426893) := ⟨Elkies28.K28Q046.datum047.prime⟩
noncomputable def split : SplitData 426893 where
  t0 := Elkies28.K28Q046.datum047.translatedRoot
  t1 := Elkies28.K28Q046.datum048.translatedRoot
  t2 := Elkies28.K28Q046.datum049.translatedRoot
  exponent := Elkies28.K28Q046.datum047.exponent
  root0 := Elkies28.K28Q046.datum047.root
  root1 := Elkies28.K28Q046.datum048.root
  root2 := Elkies28.K28Q046.datum049.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139633)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35864, by decide⟩ ⟨35865, by decide⟩ ⟨35866, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139633) = [(35864, 2), (35865, 2), (35866, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum047 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum048 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum049 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum047 (mem179 Elkies28.K28Q046.datum047 hm0) ⟨35864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum048 (mem179 Elkies28.K28Q046.datum048 hm1) ⟨35865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum049 (mem179 Elkies28.K28Q046.datum049 hm2) ⟨35866, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139633

namespace Row139634
local instance : Fact (Nat.Prime 426973) := ⟨Elkies28.K28Q046.datum051.prime⟩
noncomputable def split : SplitData 426973 where
  t0 := Elkies28.K28Q046.datum051.translatedRoot
  t1 := Elkies28.K28Q046.datum052.translatedRoot
  t2 := Elkies28.K28Q046.datum053.translatedRoot
  exponent := Elkies28.K28Q046.datum051.exponent
  root0 := Elkies28.K28Q046.datum051.root
  root1 := Elkies28.K28Q046.datum052.root
  root2 := Elkies28.K28Q046.datum053.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139634)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35868, by decide⟩ ⟨35869, by decide⟩ ⟨35870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139634) = [(35868, 2), (35869, 2), (35870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum051 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum052 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum053 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum051 (mem179 Elkies28.K28Q046.datum051 hm0) ⟨35868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum052 (mem179 Elkies28.K28Q046.datum052 hm1) ⟨35869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum053 (mem179 Elkies28.K28Q046.datum053 hm2) ⟨35870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139634

namespace Row139635
local instance : Fact (Nat.Prime 427013) := ⟨Elkies28.K28Q046.datum056.prime⟩
noncomputable def split : SplitData 427013 where
  t0 := Elkies28.K28Q046.datum056.translatedRoot
  t1 := Elkies28.K28Q046.datum057.translatedRoot
  t2 := Elkies28.K28Q046.datum058.translatedRoot
  exponent := Elkies28.K28Q046.datum056.exponent
  root0 := Elkies28.K28Q046.datum056.root
  root1 := Elkies28.K28Q046.datum057.root
  root2 := Elkies28.K28Q046.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139635)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35873, by decide⟩ ⟨35874, by decide⟩ ⟨35875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139635) = [(35873, 2), (35874, 2), (35875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum056 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum057 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum058 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum056 (mem179 Elkies28.K28Q046.datum056 hm0) ⟨35873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum057 (mem179 Elkies28.K28Q046.datum057 hm1) ⟨35874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum058 (mem179 Elkies28.K28Q046.datum058 hm2) ⟨35875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139635

namespace Row139636
local instance : Fact (Nat.Prime 427103) := ⟨Elkies28.K28Q046.datum064.prime⟩
noncomputable def split : SplitData 427103 where
  t0 := Elkies28.K28Q046.datum064.translatedRoot
  t1 := Elkies28.K28Q046.datum065.translatedRoot
  t2 := Elkies28.K28Q046.datum066.translatedRoot
  exponent := Elkies28.K28Q046.datum064.exponent
  root0 := Elkies28.K28Q046.datum064.root
  root1 := Elkies28.K28Q046.datum065.root
  root2 := Elkies28.K28Q046.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139636)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35881, by decide⟩ ⟨35882, by decide⟩ ⟨35883, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139636) = [(35881, 2), (35882, 2), (35883, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum064 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum065 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum066 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum064 (mem179 Elkies28.K28Q046.datum064 hm0) ⟨35881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum065 (mem179 Elkies28.K28Q046.datum065 hm1) ⟨35882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum066 (mem179 Elkies28.K28Q046.datum066 hm2) ⟨35883, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139636

namespace Row139637
local instance : Fact (Nat.Prime 427117) := ⟨Elkies28.K28Q046.datum067.prime⟩
noncomputable def split : SplitData 427117 where
  t0 := Elkies28.K28Q046.datum067.translatedRoot
  t1 := Elkies28.K28Q046.datum068.translatedRoot
  t2 := Elkies28.K28Q046.datum069.translatedRoot
  exponent := Elkies28.K28Q046.datum067.exponent
  root0 := Elkies28.K28Q046.datum067.root
  root1 := Elkies28.K28Q046.datum068.root
  root2 := Elkies28.K28Q046.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139637)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35884, by decide⟩ ⟨35885, by decide⟩ ⟨35886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139637) = [(35884, 2), (35885, 2), (35886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum067 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum068 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum069 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum067 (mem179 Elkies28.K28Q046.datum067 hm0) ⟨35884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum068 (mem179 Elkies28.K28Q046.datum068 hm1) ⟨35885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum069 (mem179 Elkies28.K28Q046.datum069 hm2) ⟨35886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139637

namespace Row139638
local instance : Fact (Nat.Prime 427169) := ⟨Elkies28.K28Q046.datum070.prime⟩
noncomputable def split : SplitData 427169 where
  t0 := Elkies28.K28Q046.datum070.translatedRoot
  t1 := Elkies28.K28Q046.datum071.translatedRoot
  t2 := Elkies28.K28Q046.datum072.translatedRoot
  exponent := Elkies28.K28Q046.datum070.exponent
  root0 := Elkies28.K28Q046.datum070.root
  root1 := Elkies28.K28Q046.datum071.root
  root2 := Elkies28.K28Q046.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139638)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35887, by decide⟩ ⟨35888, by decide⟩ ⟨35889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139638) = [(35887, 2), (35888, 2), (35889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum070 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum071 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum072 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum070 (mem179 Elkies28.K28Q046.datum070 hm0) ⟨35887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum071 (mem179 Elkies28.K28Q046.datum071 hm1) ⟨35888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum072 (mem179 Elkies28.K28Q046.datum072 hm2) ⟨35889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139638

namespace Row139639
local instance : Fact (Nat.Prime 427237) := ⟨Elkies28.K28Q046.datum073.prime⟩
noncomputable def split : SplitData 427237 where
  t0 := Elkies28.K28Q046.datum073.translatedRoot
  t1 := Elkies28.K28Q046.datum074.translatedRoot
  t2 := Elkies28.K28Q046.datum075.translatedRoot
  exponent := Elkies28.K28Q046.datum073.exponent
  root0 := Elkies28.K28Q046.datum073.root
  root1 := Elkies28.K28Q046.datum074.root
  root2 := Elkies28.K28Q046.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139639)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35890, by decide⟩ ⟨35891, by decide⟩ ⟨35892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139639) = [(35890, 2), (35891, 2), (35892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum073 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum074 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum075 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum073 (mem179 Elkies28.K28Q046.datum073 hm0) ⟨35890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum074 (mem179 Elkies28.K28Q046.datum074 hm1) ⟨35891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum075 (mem179 Elkies28.K28Q046.datum075 hm2) ⟨35892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139639

namespace Row139640
local instance : Fact (Nat.Prime 427279) := ⟨Elkies28.K28Q046.datum080.prime⟩
noncomputable def split : SplitData 427279 where
  t0 := Elkies28.K28Q046.datum080.translatedRoot
  t1 := Elkies28.K28Q046.datum081.translatedRoot
  t2 := Elkies28.K28Q046.datum082.translatedRoot
  exponent := Elkies28.K28Q046.datum080.exponent
  root0 := Elkies28.K28Q046.datum080.root
  root1 := Elkies28.K28Q046.datum081.root
  root2 := Elkies28.K28Q046.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139640)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35897, by decide⟩ ⟨35898, by decide⟩ ⟨35899, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139640) = [(35897, 2), (35898, 2), (35899, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum080 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum081 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum082 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum080 (mem179 Elkies28.K28Q046.datum080 hm0) ⟨35897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum081 (mem179 Elkies28.K28Q046.datum081 hm1) ⟨35898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum082 (mem179 Elkies28.K28Q046.datum082 hm2) ⟨35899, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139640

namespace Row139641
local instance : Fact (Nat.Prime 427283) := ⟨Elkies28.K28Q046.datum083.prime⟩
noncomputable def split : SplitData 427283 where
  t0 := Elkies28.K28Q046.datum083.translatedRoot
  t1 := Elkies28.K28Q046.datum084.translatedRoot
  t2 := Elkies28.K28Q046.datum085.translatedRoot
  exponent := Elkies28.K28Q046.datum083.exponent
  root0 := Elkies28.K28Q046.datum083.root
  root1 := Elkies28.K28Q046.datum084.root
  root2 := Elkies28.K28Q046.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139641)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35900, by decide⟩ ⟨35901, by decide⟩ ⟨35902, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139641) = [(35900, 2), (35901, 2), (35902, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum083 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum084 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum085 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum083 (mem179 Elkies28.K28Q046.datum083 hm0) ⟨35900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum084 (mem179 Elkies28.K28Q046.datum084 hm1) ⟨35901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum085 (mem179 Elkies28.K28Q046.datum085 hm2) ⟨35902, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139641

namespace Row139642
local instance : Fact (Nat.Prime 427433) := ⟨Elkies28.K28Q046.datum095.prime⟩
noncomputable def split : SplitData 427433 where
  t0 := Elkies28.K28Q046.datum095.translatedRoot
  t1 := Elkies28.K28Q046.datum096.translatedRoot
  t2 := Elkies28.K28Q046.datum097.translatedRoot
  exponent := Elkies28.K28Q046.datum095.exponent
  root0 := Elkies28.K28Q046.datum095.root
  root1 := Elkies28.K28Q046.datum096.root
  root2 := Elkies28.K28Q046.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139642)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35912, by decide⟩ ⟨35913, by decide⟩ ⟨35914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139642) = [(35912, 2), (35913, 2), (35914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum095 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum096 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum097 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum095 (mem179 Elkies28.K28Q046.datum095 hm0) ⟨35912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum096 (mem179 Elkies28.K28Q046.datum096 hm1) ⟨35913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum097 (mem179 Elkies28.K28Q046.datum097 hm2) ⟨35914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139642

namespace Row139643
local instance : Fact (Nat.Prime 427477) := ⟨Elkies28.K28Q046.datum100.prime⟩
noncomputable def split : SplitData 427477 where
  t0 := Elkies28.K28Q046.datum100.translatedRoot
  t1 := Elkies28.K28Q046.datum101.translatedRoot
  t2 := Elkies28.K28Q046.datum102.translatedRoot
  exponent := Elkies28.K28Q046.datum100.exponent
  root0 := Elkies28.K28Q046.datum100.root
  root1 := Elkies28.K28Q046.datum101.root
  root2 := Elkies28.K28Q046.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139643)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35917, by decide⟩ ⟨35918, by decide⟩ ⟨35919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139643) = [(35917, 2), (35918, 2), (35919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum100 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum101 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum102 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum100 (mem179 Elkies28.K28Q046.datum100 hm0) ⟨35917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum101 (mem179 Elkies28.K28Q046.datum101 hm1) ⟨35918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum102 (mem179 Elkies28.K28Q046.datum102 hm2) ⟨35919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139643

namespace Row139644
local instance : Fact (Nat.Prime 427517) := ⟨Elkies28.K28Q046.datum103.prime⟩
noncomputable def split : SplitData 427517 where
  t0 := Elkies28.K28Q046.datum103.translatedRoot
  t1 := Elkies28.K28Q046.datum104.translatedRoot
  t2 := Elkies28.K28Q046.datum105.translatedRoot
  exponent := Elkies28.K28Q046.datum103.exponent
  root0 := Elkies28.K28Q046.datum103.root
  root1 := Elkies28.K28Q046.datum104.root
  root2 := Elkies28.K28Q046.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139644)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35920, by decide⟩ ⟨35921, by decide⟩ ⟨35922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139644) = [(35920, 2), (35921, 2), (35922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum103 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum104 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum105 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum103 (mem179 Elkies28.K28Q046.datum103 hm0) ⟨35920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum104 (mem179 Elkies28.K28Q046.datum104 hm1) ⟨35921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum105 (mem179 Elkies28.K28Q046.datum105 hm2) ⟨35922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139644

namespace Row139645
local instance : Fact (Nat.Prime 427523) := ⟨Elkies28.K28Q046.datum106.prime⟩
noncomputable def split : SplitData 427523 where
  t0 := Elkies28.K28Q046.datum106.translatedRoot
  t1 := Elkies28.K28Q046.datum107.translatedRoot
  t2 := Elkies28.K28Q046.datum108.translatedRoot
  exponent := Elkies28.K28Q046.datum106.exponent
  root0 := Elkies28.K28Q046.datum106.root
  root1 := Elkies28.K28Q046.datum107.root
  root2 := Elkies28.K28Q046.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139645)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35923, by decide⟩ ⟨35924, by decide⟩ ⟨35925, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139645) = [(35923, 2), (35924, 2), (35925, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum106 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum107 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum108 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum106 (mem179 Elkies28.K28Q046.datum106 hm0) ⟨35923, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum107 (mem179 Elkies28.K28Q046.datum107 hm1) ⟨35924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum108 (mem179 Elkies28.K28Q046.datum108 hm2) ⟨35925, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139645

namespace Row139646
local instance : Fact (Nat.Prime 427681) := ⟨Elkies28.K28Q046.datum113.prime⟩
noncomputable def split : SplitData 427681 where
  t0 := Elkies28.K28Q046.datum113.translatedRoot
  t1 := Elkies28.K28Q046.datum114.translatedRoot
  t2 := Elkies28.K28Q046.datum115.translatedRoot
  exponent := Elkies28.K28Q046.datum113.exponent
  root0 := Elkies28.K28Q046.datum113.root
  root1 := Elkies28.K28Q046.datum114.root
  root2 := Elkies28.K28Q046.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139646)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35930, by decide⟩ ⟨35931, by decide⟩ ⟨35932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139646) = [(35930, 2), (35931, 2), (35932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum113 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum114 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum115 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum113 (mem179 Elkies28.K28Q046.datum113 hm0) ⟨35930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum114 (mem179 Elkies28.K28Q046.datum114 hm1) ⟨35931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum115 (mem179 Elkies28.K28Q046.datum115 hm2) ⟨35932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139646

namespace Row139647
local instance : Fact (Nat.Prime 427781) := ⟨Elkies28.K28Q046.datum120.prime⟩
noncomputable def split : SplitData 427781 where
  t0 := Elkies28.K28Q046.datum120.translatedRoot
  t1 := Elkies28.K28Q046.datum121.translatedRoot
  t2 := Elkies28.K28Q046.datum122.translatedRoot
  exponent := Elkies28.K28Q046.datum120.exponent
  root0 := Elkies28.K28Q046.datum120.root
  root1 := Elkies28.K28Q046.datum121.root
  root2 := Elkies28.K28Q046.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139647)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨35937, by decide⟩ ⟨35938, by decide⟩ ⟨35939, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139647) = [(35937, 2), (35938, 2), (35939, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum120 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum121 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q046.datum122 ∈ Elkies28.K28C179.rawData := by simp [Elkies28.K28C179.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q046.datum120 (mem179 Elkies28.K28Q046.datum120 hm0) ⟨35937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum121 (mem179 Elkies28.K28Q046.datum121 hm1) ⟨35938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q046.datum122 (mem179 Elkies28.K28Q046.datum122 hm2) ⟨35939, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139647

def part000 : List (Fin 149155) := [rowFin 139548, rowFin 139549, rowFin 139550, rowFin 139551, rowFin 139552, rowFin 139553, rowFin 139554, rowFin 139555, rowFin 139556, rowFin 139557]

def part001 : List (Fin 149155) := [rowFin 139558, rowFin 139559, rowFin 139560, rowFin 139561, rowFin 139562, rowFin 139563, rowFin 139564, rowFin 139565, rowFin 139566, rowFin 139567]

def part002 : List (Fin 149155) := [rowFin 139568, rowFin 139569, rowFin 139570, rowFin 139571, rowFin 139572, rowFin 139573, rowFin 139574, rowFin 139575, rowFin 139576, rowFin 139577]

def part003 : List (Fin 149155) := [rowFin 139578, rowFin 139579, rowFin 139580, rowFin 139581, rowFin 139582, rowFin 139583, rowFin 139584, rowFin 139585, rowFin 139586, rowFin 139587]

def part004 : List (Fin 149155) := [rowFin 139588, rowFin 139589, rowFin 139590, rowFin 139591, rowFin 139592, rowFin 139593, rowFin 139594, rowFin 139595, rowFin 139596, rowFin 139597]

def part005 : List (Fin 149155) := [rowFin 139598, rowFin 139599, rowFin 139600, rowFin 139601, rowFin 139602, rowFin 139603, rowFin 139604, rowFin 139605, rowFin 139606, rowFin 139607]

def part006 : List (Fin 149155) := [rowFin 139608, rowFin 139609, rowFin 139610, rowFin 139611, rowFin 139612, rowFin 139613, rowFin 139614, rowFin 139615, rowFin 139616, rowFin 139617]

def part007 : List (Fin 149155) := [rowFin 139618, rowFin 139619, rowFin 139620, rowFin 139621, rowFin 139622, rowFin 139623, rowFin 139624, rowFin 139625, rowFin 139626, rowFin 139627]

def part008 : List (Fin 149155) := [rowFin 139628, rowFin 139629, rowFin 139630, rowFin 139631, rowFin 139632, rowFin 139633, rowFin 139634, rowFin 139635, rowFin 139636, rowFin 139637]

def part009 : List (Fin 149155) := [rowFin 139638, rowFin 139639, rowFin 139640, rowFin 139641, rowFin 139642, rowFin 139643, rowFin 139644, rowFin 139645, rowFin 139646, rowFin 139647]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139548.done (And.intro Row139549.done (And.intro Row139550.done (And.intro Row139551.done (And.intro Row139552.done (And.intro Row139553.done (And.intro Row139554.done (And.intro Row139555.done (And.intro Row139556.done (Row139557.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139558.done (And.intro Row139559.done (And.intro Row139560.done (And.intro Row139561.done (And.intro Row139562.done (And.intro Row139563.done (And.intro Row139564.done (And.intro Row139565.done (And.intro Row139566.done (Row139567.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139568.done (And.intro Row139569.done (And.intro Row139570.done (And.intro Row139571.done (And.intro Row139572.done (And.intro Row139573.done (And.intro Row139574.done (And.intro Row139575.done (And.intro Row139576.done (Row139577.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139578.done (And.intro Row139579.done (And.intro Row139580.done (And.intro Row139581.done (And.intro Row139582.done (And.intro Row139583.done (And.intro Row139584.done (And.intro Row139585.done (And.intro Row139586.done (Row139587.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139588.done (And.intro Row139589.done (And.intro Row139590.done (And.intro Row139591.done (And.intro Row139592.done (And.intro Row139593.done (And.intro Row139594.done (And.intro Row139595.done (And.intro Row139596.done (Row139597.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139598.done (And.intro Row139599.done (And.intro Row139600.done (And.intro Row139601.done (And.intro Row139602.done (And.intro Row139603.done (And.intro Row139604.done (And.intro Row139605.done (And.intro Row139606.done (Row139607.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139608.done (And.intro Row139609.done (And.intro Row139610.done (And.intro Row139611.done (And.intro Row139612.done (And.intro Row139613.done (And.intro Row139614.done (And.intro Row139615.done (And.intro Row139616.done (Row139617.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139618.done (And.intro Row139619.done (And.intro Row139620.done (And.intro Row139621.done (And.intro Row139622.done (And.intro Row139623.done (And.intro Row139624.done (And.intro Row139625.done (And.intro Row139626.done (Row139627.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139628.done (And.intro Row139629.done (And.intro Row139630.done (And.intro Row139631.done (And.intro Row139632.done (And.intro Row139633.done (And.intro Row139634.done (And.intro Row139635.done (And.intro Row139636.done (Row139637.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139638.done (And.intro Row139639.done (And.intro Row139640.done (And.intro Row139641.done (And.intro Row139642.done (And.intro Row139643.done (And.intro Row139644.done (And.intro Row139645.done (And.intro Row139646.done (Row139647.done)))))))))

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
end Elkies28.ScalarShards.G060
