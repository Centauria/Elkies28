import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q041
import roots.K28Q042
import roots.K28Q043

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G058
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem171 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C171.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem172 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C172.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem173 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C173.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N021.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

namespace Row139348
local instance : Fact (Nat.Prime 406271) := ⟨Elkies28.K28Q041.datum384.prime⟩
noncomputable def split : SplitData 406271 where
  t0 := Elkies28.K28Q041.datum384.translatedRoot
  t1 := Elkies28.K28Q041.datum385.translatedRoot
  t2 := Elkies28.K28Q041.datum386.translatedRoot
  exponent := Elkies28.K28Q041.datum384.exponent
  root0 := Elkies28.K28Q041.datum384.root
  root1 := Elkies28.K28Q041.datum385.root
  root2 := Elkies28.K28Q041.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139348)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34201, by decide⟩ ⟨34202, by decide⟩ ⟨34203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139348) = [(34201, 2), (34202, 2), (34203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum384 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum385 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum386 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum384 (mem171 Elkies28.K28Q041.datum384 hm0) ⟨34201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum385 (mem171 Elkies28.K28Q041.datum385 hm1) ⟨34202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum386 (mem171 Elkies28.K28Q041.datum386 hm2) ⟨34203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139348

namespace Row139349
local instance : Fact (Nat.Prime 406403) := ⟨Elkies28.K28Q041.datum393.prime⟩
noncomputable def split : SplitData 406403 where
  t0 := Elkies28.K28Q041.datum393.translatedRoot
  t1 := Elkies28.K28Q041.datum394.translatedRoot
  t2 := Elkies28.K28Q041.datum395.translatedRoot
  exponent := Elkies28.K28Q041.datum393.exponent
  root0 := Elkies28.K28Q041.datum393.root
  root1 := Elkies28.K28Q041.datum394.root
  root2 := Elkies28.K28Q041.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139349)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34210, by decide⟩ ⟨34211, by decide⟩ ⟨34212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139349) = [(34210, 2), (34211, 2), (34212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum393 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum394 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q041.datum395 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q041.datum393 (mem171 Elkies28.K28Q041.datum393 hm0) ⟨34210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum394 (mem171 Elkies28.K28Q041.datum394 hm1) ⟨34211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q041.datum395 (mem171 Elkies28.K28Q041.datum395 hm2) ⟨34212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139349

namespace Row139350
local instance : Fact (Nat.Prime 406579) := ⟨Elkies28.K28Q042.datum006.prime⟩
noncomputable def split : SplitData 406579 where
  t0 := Elkies28.K28Q042.datum006.translatedRoot
  t1 := Elkies28.K28Q042.datum007.translatedRoot
  t2 := Elkies28.K28Q042.datum008.translatedRoot
  exponent := Elkies28.K28Q042.datum006.exponent
  root0 := Elkies28.K28Q042.datum006.root
  root1 := Elkies28.K28Q042.datum007.root
  root2 := Elkies28.K28Q042.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139350)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34223, by decide⟩ ⟨34224, by decide⟩ ⟨34225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139350) = [(34223, 2), (34224, 2), (34225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum006 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum007 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum008 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum006 (mem171 Elkies28.K28Q042.datum006 hm0) ⟨34223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum007 (mem171 Elkies28.K28Q042.datum007 hm1) ⟨34224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum008 (mem171 Elkies28.K28Q042.datum008 hm2) ⟨34225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139350

namespace Row139351
local instance : Fact (Nat.Prime 406649) := ⟨Elkies28.K28Q042.datum011.prime⟩
noncomputable def split : SplitData 406649 where
  t0 := Elkies28.K28Q042.datum011.translatedRoot
  t1 := Elkies28.K28Q042.datum012.translatedRoot
  t2 := Elkies28.K28Q042.datum013.translatedRoot
  exponent := Elkies28.K28Q042.datum011.exponent
  root0 := Elkies28.K28Q042.datum011.root
  root1 := Elkies28.K28Q042.datum012.root
  root2 := Elkies28.K28Q042.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139351)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34228, by decide⟩ ⟨34229, by decide⟩ ⟨34230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139351) = [(34228, 2), (34229, 2), (34230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum011 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum012 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum013 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum011 (mem171 Elkies28.K28Q042.datum011 hm0) ⟨34228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum012 (mem171 Elkies28.K28Q042.datum012 hm1) ⟨34229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum013 (mem171 Elkies28.K28Q042.datum013 hm2) ⟨34230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139351

namespace Row139352
local instance : Fact (Nat.Prime 406699) := ⟨Elkies28.K28Q042.datum015.prime⟩
noncomputable def split : SplitData 406699 where
  t0 := Elkies28.K28Q042.datum015.translatedRoot
  t1 := Elkies28.K28Q042.datum016.translatedRoot
  t2 := Elkies28.K28Q042.datum017.translatedRoot
  exponent := Elkies28.K28Q042.datum015.exponent
  root0 := Elkies28.K28Q042.datum015.root
  root1 := Elkies28.K28Q042.datum016.root
  root2 := Elkies28.K28Q042.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139352)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34232, by decide⟩ ⟨34233, by decide⟩ ⟨34234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139352) = [(34232, 2), (34233, 2), (34234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum015 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum016 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum017 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum015 (mem171 Elkies28.K28Q042.datum015 hm0) ⟨34232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum016 (mem171 Elkies28.K28Q042.datum016 hm1) ⟨34233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum017 (mem171 Elkies28.K28Q042.datum017 hm2) ⟨34234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139352

namespace Row139353
local instance : Fact (Nat.Prime 406729) := ⟨Elkies28.K28Q042.datum019.prime⟩
noncomputable def split : SplitData 406729 where
  t0 := Elkies28.K28Q042.datum019.translatedRoot
  t1 := Elkies28.K28Q042.datum020.translatedRoot
  t2 := Elkies28.K28Q042.datum021.translatedRoot
  exponent := Elkies28.K28Q042.datum019.exponent
  root0 := Elkies28.K28Q042.datum019.root
  root1 := Elkies28.K28Q042.datum020.root
  root2 := Elkies28.K28Q042.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139353)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34236, by decide⟩ ⟨34237, by decide⟩ ⟨34238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139353) = [(34236, 2), (34237, 2), (34238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum019 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum020 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum021 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum019 (mem171 Elkies28.K28Q042.datum019 hm0) ⟨34236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum020 (mem171 Elkies28.K28Q042.datum020 hm1) ⟨34237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum021 (mem171 Elkies28.K28Q042.datum021 hm2) ⟨34238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139353

namespace Row139354
local instance : Fact (Nat.Prime 406811) := ⟨Elkies28.K28Q042.datum023.prime⟩
noncomputable def split : SplitData 406811 where
  t0 := Elkies28.K28Q042.datum023.translatedRoot
  t1 := Elkies28.K28Q042.datum024.translatedRoot
  t2 := Elkies28.K28Q042.datum025.translatedRoot
  exponent := Elkies28.K28Q042.datum023.exponent
  root0 := Elkies28.K28Q042.datum023.root
  root1 := Elkies28.K28Q042.datum024.root
  root2 := Elkies28.K28Q042.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139354)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34240, by decide⟩ ⟨34241, by decide⟩ ⟨34242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139354) = [(34240, 2), (34241, 2), (34242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum023 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum024 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum025 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum023 (mem171 Elkies28.K28Q042.datum023 hm0) ⟨34240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum024 (mem171 Elkies28.K28Q042.datum024 hm1) ⟨34241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum025 (mem171 Elkies28.K28Q042.datum025 hm2) ⟨34242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139354

namespace Row139355
local instance : Fact (Nat.Prime 406907) := ⟨Elkies28.K28Q042.datum030.prime⟩
noncomputable def split : SplitData 406907 where
  t0 := Elkies28.K28Q042.datum030.translatedRoot
  t1 := Elkies28.K28Q042.datum031.translatedRoot
  t2 := Elkies28.K28Q042.datum032.translatedRoot
  exponent := Elkies28.K28Q042.datum030.exponent
  root0 := Elkies28.K28Q042.datum030.root
  root1 := Elkies28.K28Q042.datum031.root
  root2 := Elkies28.K28Q042.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139355)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34247, by decide⟩ ⟨34248, by decide⟩ ⟨34249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139355) = [(34247, 2), (34248, 2), (34249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum030 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum031 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum032 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum030 (mem171 Elkies28.K28Q042.datum030 hm0) ⟨34247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum031 (mem171 Elkies28.K28Q042.datum031 hm1) ⟨34248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum032 (mem171 Elkies28.K28Q042.datum032 hm2) ⟨34249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139355

namespace Row139356
local instance : Fact (Nat.Prime 407047) := ⟨Elkies28.K28Q042.datum036.prime⟩
noncomputable def split : SplitData 407047 where
  t0 := Elkies28.K28Q042.datum036.translatedRoot
  t1 := Elkies28.K28Q042.datum037.translatedRoot
  t2 := Elkies28.K28Q042.datum038.translatedRoot
  exponent := Elkies28.K28Q042.datum036.exponent
  root0 := Elkies28.K28Q042.datum036.root
  root1 := Elkies28.K28Q042.datum037.root
  root2 := Elkies28.K28Q042.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139356)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34253, by decide⟩ ⟨34254, by decide⟩ ⟨34255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139356) = [(34253, 2), (34254, 2), (34255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum036 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum037 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum038 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum036 (mem171 Elkies28.K28Q042.datum036 hm0) ⟨34253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum037 (mem171 Elkies28.K28Q042.datum037 hm1) ⟨34254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum038 (mem171 Elkies28.K28Q042.datum038 hm2) ⟨34255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139356

namespace Row139357
local instance : Fact (Nat.Prime 407153) := ⟨Elkies28.K28Q042.datum043.prime⟩
noncomputable def split : SplitData 407153 where
  t0 := Elkies28.K28Q042.datum043.translatedRoot
  t1 := Elkies28.K28Q042.datum044.translatedRoot
  t2 := Elkies28.K28Q042.datum045.translatedRoot
  exponent := Elkies28.K28Q042.datum043.exponent
  root0 := Elkies28.K28Q042.datum043.root
  root1 := Elkies28.K28Q042.datum044.root
  root2 := Elkies28.K28Q042.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139357)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34260, by decide⟩ ⟨34261, by decide⟩ ⟨34262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139357) = [(34260, 2), (34261, 2), (34262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum043 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum044 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum045 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum043 (mem171 Elkies28.K28Q042.datum043 hm0) ⟨34260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum044 (mem171 Elkies28.K28Q042.datum044 hm1) ⟨34261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum045 (mem171 Elkies28.K28Q042.datum045 hm2) ⟨34262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139357

namespace Row139358
local instance : Fact (Nat.Prime 407207) := ⟨Elkies28.K28Q042.datum050.prime⟩
noncomputable def split : SplitData 407207 where
  t0 := Elkies28.K28Q042.datum050.translatedRoot
  t1 := Elkies28.K28Q042.datum051.translatedRoot
  t2 := Elkies28.K28Q042.datum052.translatedRoot
  exponent := Elkies28.K28Q042.datum050.exponent
  root0 := Elkies28.K28Q042.datum050.root
  root1 := Elkies28.K28Q042.datum051.root
  root2 := Elkies28.K28Q042.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139358)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34267, by decide⟩ ⟨34268, by decide⟩ ⟨34269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139358) = [(34267, 2), (34268, 2), (34269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum050 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum051 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum052 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum050 (mem171 Elkies28.K28Q042.datum050 hm0) ⟨34267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum051 (mem171 Elkies28.K28Q042.datum051 hm1) ⟨34268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum052 (mem171 Elkies28.K28Q042.datum052 hm2) ⟨34269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139358

namespace Row139359
local instance : Fact (Nat.Prime 407273) := ⟨Elkies28.K28Q042.datum059.prime⟩
noncomputable def split : SplitData 407273 where
  t0 := Elkies28.K28Q042.datum059.translatedRoot
  t1 := Elkies28.K28Q042.datum060.translatedRoot
  t2 := Elkies28.K28Q042.datum061.translatedRoot
  exponent := Elkies28.K28Q042.datum059.exponent
  root0 := Elkies28.K28Q042.datum059.root
  root1 := Elkies28.K28Q042.datum060.root
  root2 := Elkies28.K28Q042.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139359)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34276, by decide⟩ ⟨34277, by decide⟩ ⟨34278, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139359) = [(34276, 2), (34277, 2), (34278, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum059 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum060 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum061 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum059 (mem171 Elkies28.K28Q042.datum059 hm0) ⟨34276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum060 (mem171 Elkies28.K28Q042.datum060 hm1) ⟨34277, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum061 (mem171 Elkies28.K28Q042.datum061 hm2) ⟨34278, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139359

namespace Row139360
local instance : Fact (Nat.Prime 407287) := ⟨Elkies28.K28Q042.datum062.prime⟩
noncomputable def split : SplitData 407287 where
  t0 := Elkies28.K28Q042.datum062.translatedRoot
  t1 := Elkies28.K28Q042.datum063.translatedRoot
  t2 := Elkies28.K28Q042.datum064.translatedRoot
  exponent := Elkies28.K28Q042.datum062.exponent
  root0 := Elkies28.K28Q042.datum062.root
  root1 := Elkies28.K28Q042.datum063.root
  root2 := Elkies28.K28Q042.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139360)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34279, by decide⟩ ⟨34280, by decide⟩ ⟨34281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139360) = [(34279, 2), (34280, 2), (34281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum062 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum063 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum064 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum062 (mem171 Elkies28.K28Q042.datum062 hm0) ⟨34279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum063 (mem171 Elkies28.K28Q042.datum063 hm1) ⟨34280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum064 (mem171 Elkies28.K28Q042.datum064 hm2) ⟨34281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139360

namespace Row139361
local instance : Fact (Nat.Prime 407291) := ⟨Elkies28.K28Q042.datum065.prime⟩
noncomputable def split : SplitData 407291 where
  t0 := Elkies28.K28Q042.datum065.translatedRoot
  t1 := Elkies28.K28Q042.datum066.translatedRoot
  t2 := Elkies28.K28Q042.datum067.translatedRoot
  exponent := Elkies28.K28Q042.datum065.exponent
  root0 := Elkies28.K28Q042.datum065.root
  root1 := Elkies28.K28Q042.datum066.root
  root2 := Elkies28.K28Q042.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139361)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34282, by decide⟩ ⟨34283, by decide⟩ ⟨34284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139361) = [(34282, 2), (34283, 2), (34284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum065 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum066 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum067 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum065 (mem171 Elkies28.K28Q042.datum065 hm0) ⟨34282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum066 (mem171 Elkies28.K28Q042.datum066 hm1) ⟨34283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum067 (mem171 Elkies28.K28Q042.datum067 hm2) ⟨34284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139361

namespace Row139362
local instance : Fact (Nat.Prime 407359) := ⟨Elkies28.K28Q042.datum071.prime⟩
noncomputable def split : SplitData 407359 where
  t0 := Elkies28.K28Q042.datum071.translatedRoot
  t1 := Elkies28.K28Q042.datum072.translatedRoot
  t2 := Elkies28.K28Q042.datum073.translatedRoot
  exponent := Elkies28.K28Q042.datum071.exponent
  root0 := Elkies28.K28Q042.datum071.root
  root1 := Elkies28.K28Q042.datum072.root
  root2 := Elkies28.K28Q042.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139362)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34288, by decide⟩ ⟨34289, by decide⟩ ⟨34290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139362) = [(34288, 2), (34289, 2), (34290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum071 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum072 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum073 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum071 (mem171 Elkies28.K28Q042.datum071 hm0) ⟨34288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum072 (mem171 Elkies28.K28Q042.datum072 hm1) ⟨34289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum073 (mem171 Elkies28.K28Q042.datum073 hm2) ⟨34290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139362

namespace Row139363
local instance : Fact (Nat.Prime 407377) := ⟨Elkies28.K28Q042.datum075.prime⟩
noncomputable def split : SplitData 407377 where
  t0 := Elkies28.K28Q042.datum075.translatedRoot
  t1 := Elkies28.K28Q042.datum076.translatedRoot
  t2 := Elkies28.K28Q042.datum077.translatedRoot
  exponent := Elkies28.K28Q042.datum075.exponent
  root0 := Elkies28.K28Q042.datum075.root
  root1 := Elkies28.K28Q042.datum076.root
  root2 := Elkies28.K28Q042.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139363)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34292, by decide⟩ ⟨34293, by decide⟩ ⟨34294, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139363) = [(34292, 2), (34293, 2), (34294, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum075 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum076 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum077 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum075 (mem171 Elkies28.K28Q042.datum075 hm0) ⟨34292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum076 (mem171 Elkies28.K28Q042.datum076 hm1) ⟨34293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum077 (mem171 Elkies28.K28Q042.datum077 hm2) ⟨34294, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139363

namespace Row139364
local instance : Fact (Nat.Prime 407383) := ⟨Elkies28.K28Q042.datum078.prime⟩
noncomputable def split : SplitData 407383 where
  t0 := Elkies28.K28Q042.datum078.translatedRoot
  t1 := Elkies28.K28Q042.datum079.translatedRoot
  t2 := Elkies28.K28Q042.datum080.translatedRoot
  exponent := Elkies28.K28Q042.datum078.exponent
  root0 := Elkies28.K28Q042.datum078.root
  root1 := Elkies28.K28Q042.datum079.root
  root2 := Elkies28.K28Q042.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139364)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34295, by decide⟩ ⟨34296, by decide⟩ ⟨34297, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139364) = [(34295, 2), (34296, 2), (34297, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum078 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum079 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum080 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum078 (mem171 Elkies28.K28Q042.datum078 hm0) ⟨34295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum079 (mem171 Elkies28.K28Q042.datum079 hm1) ⟨34296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum080 (mem171 Elkies28.K28Q042.datum080 hm2) ⟨34297, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139364

namespace Row139365
local instance : Fact (Nat.Prime 407483) := ⟨Elkies28.K28Q042.datum083.prime⟩
noncomputable def split : SplitData 407483 where
  t0 := Elkies28.K28Q042.datum083.translatedRoot
  t1 := Elkies28.K28Q042.datum084.translatedRoot
  t2 := Elkies28.K28Q042.datum085.translatedRoot
  exponent := Elkies28.K28Q042.datum083.exponent
  root0 := Elkies28.K28Q042.datum083.root
  root1 := Elkies28.K28Q042.datum084.root
  root2 := Elkies28.K28Q042.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139365)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34300, by decide⟩ ⟨34301, by decide⟩ ⟨34302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139365) = [(34300, 2), (34301, 2), (34302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum083 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum084 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum085 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum083 (mem171 Elkies28.K28Q042.datum083 hm0) ⟨34300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum084 (mem171 Elkies28.K28Q042.datum084 hm1) ⟨34301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum085 (mem171 Elkies28.K28Q042.datum085 hm2) ⟨34302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139365

namespace Row139366
local instance : Fact (Nat.Prime 407567) := ⟨Elkies28.K28Q042.datum089.prime⟩
noncomputable def split : SplitData 407567 where
  t0 := Elkies28.K28Q042.datum089.translatedRoot
  t1 := Elkies28.K28Q042.datum090.translatedRoot
  t2 := Elkies28.K28Q042.datum091.translatedRoot
  exponent := Elkies28.K28Q042.datum089.exponent
  root0 := Elkies28.K28Q042.datum089.root
  root1 := Elkies28.K28Q042.datum090.root
  root2 := Elkies28.K28Q042.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139366)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34306, by decide⟩ ⟨34307, by decide⟩ ⟨34308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139366) = [(34306, 2), (34307, 2), (34308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum089 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum090 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum091 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum089 (mem171 Elkies28.K28Q042.datum089 hm0) ⟨34306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum090 (mem171 Elkies28.K28Q042.datum090 hm1) ⟨34307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum091 (mem171 Elkies28.K28Q042.datum091 hm2) ⟨34308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139366

namespace Row139367
local instance : Fact (Nat.Prime 407573) := ⟨Elkies28.K28Q042.datum092.prime⟩
noncomputable def split : SplitData 407573 where
  t0 := Elkies28.K28Q042.datum092.translatedRoot
  t1 := Elkies28.K28Q042.datum093.translatedRoot
  t2 := Elkies28.K28Q042.datum094.translatedRoot
  exponent := Elkies28.K28Q042.datum092.exponent
  root0 := Elkies28.K28Q042.datum092.root
  root1 := Elkies28.K28Q042.datum093.root
  root2 := Elkies28.K28Q042.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139367)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34309, by decide⟩ ⟨34310, by decide⟩ ⟨34311, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139367) = [(34309, 2), (34310, 2), (34311, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum092 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum093 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum094 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum092 (mem171 Elkies28.K28Q042.datum092 hm0) ⟨34309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum093 (mem171 Elkies28.K28Q042.datum093 hm1) ⟨34310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum094 (mem171 Elkies28.K28Q042.datum094 hm2) ⟨34311, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139367

namespace Row139368
local instance : Fact (Nat.Prime 407587) := ⟨Elkies28.K28Q042.datum096.prime⟩
noncomputable def split : SplitData 407587 where
  t0 := Elkies28.K28Q042.datum096.translatedRoot
  t1 := Elkies28.K28Q042.datum097.translatedRoot
  t2 := Elkies28.K28Q042.datum098.translatedRoot
  exponent := Elkies28.K28Q042.datum096.exponent
  root0 := Elkies28.K28Q042.datum096.root
  root1 := Elkies28.K28Q042.datum097.root
  root2 := Elkies28.K28Q042.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139368)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34313, by decide⟩ ⟨34314, by decide⟩ ⟨34315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139368) = [(34313, 2), (34314, 2), (34315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum096 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum097 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum098 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum096 (mem171 Elkies28.K28Q042.datum096 hm0) ⟨34313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum097 (mem171 Elkies28.K28Q042.datum097 hm1) ⟨34314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum098 (mem171 Elkies28.K28Q042.datum098 hm2) ⟨34315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139368

namespace Row139369
local instance : Fact (Nat.Prime 407599) := ⟨Elkies28.K28Q042.datum099.prime⟩
noncomputable def split : SplitData 407599 where
  t0 := Elkies28.K28Q042.datum099.translatedRoot
  t1 := Elkies28.K28Q042.datum100.translatedRoot
  t2 := Elkies28.K28Q042.datum101.translatedRoot
  exponent := Elkies28.K28Q042.datum099.exponent
  root0 := Elkies28.K28Q042.datum099.root
  root1 := Elkies28.K28Q042.datum100.root
  root2 := Elkies28.K28Q042.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139369)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34316, by decide⟩ ⟨34317, by decide⟩ ⟨34318, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139369) = [(34316, 2), (34317, 2), (34318, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum099 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum100 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum101 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum099 (mem171 Elkies28.K28Q042.datum099 hm0) ⟨34316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum100 (mem171 Elkies28.K28Q042.datum100 hm1) ⟨34317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum101 (mem171 Elkies28.K28Q042.datum101 hm2) ⟨34318, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139369

namespace Row139370
local instance : Fact (Nat.Prime 407651) := ⟨Elkies28.K28Q042.datum104.prime⟩
noncomputable def split : SplitData 407651 where
  t0 := Elkies28.K28Q042.datum104.translatedRoot
  t1 := Elkies28.K28Q042.datum105.translatedRoot
  t2 := Elkies28.K28Q042.datum106.translatedRoot
  exponent := Elkies28.K28Q042.datum104.exponent
  root0 := Elkies28.K28Q042.datum104.root
  root1 := Elkies28.K28Q042.datum105.root
  root2 := Elkies28.K28Q042.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139370)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34321, by decide⟩ ⟨34322, by decide⟩ ⟨34323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139370) = [(34321, 2), (34322, 2), (34323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum104 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum105 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum106 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum104 (mem171 Elkies28.K28Q042.datum104 hm0) ⟨34321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum105 (mem171 Elkies28.K28Q042.datum105 hm1) ⟨34322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum106 (mem171 Elkies28.K28Q042.datum106 hm2) ⟨34323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139370

namespace Row139371
local instance : Fact (Nat.Prime 407699) := ⟨Elkies28.K28Q042.datum109.prime⟩
noncomputable def split : SplitData 407699 where
  t0 := Elkies28.K28Q042.datum109.translatedRoot
  t1 := Elkies28.K28Q042.datum110.translatedRoot
  t2 := Elkies28.K28Q042.datum111.translatedRoot
  exponent := Elkies28.K28Q042.datum109.exponent
  root0 := Elkies28.K28Q042.datum109.root
  root1 := Elkies28.K28Q042.datum110.root
  root2 := Elkies28.K28Q042.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139371)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34326, by decide⟩ ⟨34327, by decide⟩ ⟨34328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139371) = [(34326, 2), (34327, 2), (34328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum109 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum110 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum111 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum109 (mem171 Elkies28.K28Q042.datum109 hm0) ⟨34326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum110 (mem171 Elkies28.K28Q042.datum110 hm1) ⟨34327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum111 (mem171 Elkies28.K28Q042.datum111 hm2) ⟨34328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139371

namespace Row139372
local instance : Fact (Nat.Prime 407707) := ⟨Elkies28.K28Q042.datum112.prime⟩
noncomputable def split : SplitData 407707 where
  t0 := Elkies28.K28Q042.datum112.translatedRoot
  t1 := Elkies28.K28Q042.datum113.translatedRoot
  t2 := Elkies28.K28Q042.datum114.translatedRoot
  exponent := Elkies28.K28Q042.datum112.exponent
  root0 := Elkies28.K28Q042.datum112.root
  root1 := Elkies28.K28Q042.datum113.root
  root2 := Elkies28.K28Q042.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139372)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34329, by decide⟩ ⟨34330, by decide⟩ ⟨34331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139372) = [(34329, 2), (34330, 2), (34331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum112 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum113 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum114 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum112 (mem171 Elkies28.K28Q042.datum112 hm0) ⟨34329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum113 (mem171 Elkies28.K28Q042.datum113 hm1) ⟨34330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum114 (mem171 Elkies28.K28Q042.datum114 hm2) ⟨34331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139372

namespace Row139373
local instance : Fact (Nat.Prime 408071) := ⟨Elkies28.K28Q042.datum136.prime⟩
noncomputable def split : SplitData 408071 where
  t0 := Elkies28.K28Q042.datum136.translatedRoot
  t1 := Elkies28.K28Q042.datum137.translatedRoot
  t2 := Elkies28.K28Q042.datum138.translatedRoot
  exponent := Elkies28.K28Q042.datum136.exponent
  root0 := Elkies28.K28Q042.datum136.root
  root1 := Elkies28.K28Q042.datum137.root
  root2 := Elkies28.K28Q042.datum138.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139373)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34353, by decide⟩ ⟨34354, by decide⟩ ⟨34355, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139373) = [(34353, 2), (34354, 2), (34355, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum136 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum137 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum138 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum136 (mem171 Elkies28.K28Q042.datum136 hm0) ⟨34353, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum137 (mem171 Elkies28.K28Q042.datum137 hm1) ⟨34354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum138 (mem171 Elkies28.K28Q042.datum138 hm2) ⟨34355, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139373

namespace Row139374
local instance : Fact (Nat.Prime 408169) := ⟨Elkies28.K28Q042.datum141.prime⟩
noncomputable def split : SplitData 408169 where
  t0 := Elkies28.K28Q042.datum141.translatedRoot
  t1 := Elkies28.K28Q042.datum142.translatedRoot
  t2 := Elkies28.K28Q042.datum143.translatedRoot
  exponent := Elkies28.K28Q042.datum141.exponent
  root0 := Elkies28.K28Q042.datum141.root
  root1 := Elkies28.K28Q042.datum142.root
  root2 := Elkies28.K28Q042.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139374)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34358, by decide⟩ ⟨34359, by decide⟩ ⟨34360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139374) = [(34358, 2), (34359, 2), (34360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum141 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum142 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum143 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum141 (mem171 Elkies28.K28Q042.datum141 hm0) ⟨34358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum142 (mem171 Elkies28.K28Q042.datum142 hm1) ⟨34359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum143 (mem171 Elkies28.K28Q042.datum143 hm2) ⟨34360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139374

namespace Row139375
local instance : Fact (Nat.Prime 408203) := ⟨Elkies28.K28Q042.datum145.prime⟩
noncomputable def split : SplitData 408203 where
  t0 := Elkies28.K28Q042.datum145.translatedRoot
  t1 := Elkies28.K28Q042.datum146.translatedRoot
  t2 := Elkies28.K28Q042.datum147.translatedRoot
  exponent := Elkies28.K28Q042.datum145.exponent
  root0 := Elkies28.K28Q042.datum145.root
  root1 := Elkies28.K28Q042.datum146.root
  root2 := Elkies28.K28Q042.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139375)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34362, by decide⟩ ⟨34363, by decide⟩ ⟨34364, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139375) = [(34362, 2), (34363, 2), (34364, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum145 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum146 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum147 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum145 (mem171 Elkies28.K28Q042.datum145 hm0) ⟨34362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum146 (mem171 Elkies28.K28Q042.datum146 hm1) ⟨34363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum147 (mem171 Elkies28.K28Q042.datum147 hm2) ⟨34364, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139375

namespace Row139376
local instance : Fact (Nat.Prime 408217) := ⟨Elkies28.K28Q042.datum149.prime⟩
noncomputable def split : SplitData 408217 where
  t0 := Elkies28.K28Q042.datum149.translatedRoot
  t1 := Elkies28.K28Q042.datum150.translatedRoot
  t2 := Elkies28.K28Q042.datum151.translatedRoot
  exponent := Elkies28.K28Q042.datum149.exponent
  root0 := Elkies28.K28Q042.datum149.root
  root1 := Elkies28.K28Q042.datum150.root
  root2 := Elkies28.K28Q042.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139376)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34366, by decide⟩ ⟨34367, by decide⟩ ⟨34368, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139376) = [(34366, 2), (34367, 2), (34368, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum149 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum150 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum151 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum149 (mem171 Elkies28.K28Q042.datum149 hm0) ⟨34366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum150 (mem171 Elkies28.K28Q042.datum150 hm1) ⟨34367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum151 (mem171 Elkies28.K28Q042.datum151 hm2) ⟨34368, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139376

namespace Row139377
local instance : Fact (Nat.Prime 408251) := ⟨Elkies28.K28Q042.datum153.prime⟩
noncomputable def split : SplitData 408251 where
  t0 := Elkies28.K28Q042.datum153.translatedRoot
  t1 := Elkies28.K28Q042.datum154.translatedRoot
  t2 := Elkies28.K28Q042.datum155.translatedRoot
  exponent := Elkies28.K28Q042.datum153.exponent
  root0 := Elkies28.K28Q042.datum153.root
  root1 := Elkies28.K28Q042.datum154.root
  root2 := Elkies28.K28Q042.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139377)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34370, by decide⟩ ⟨34371, by decide⟩ ⟨34372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139377) = [(34370, 2), (34371, 2), (34372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum153 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum154 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum155 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum153 (mem171 Elkies28.K28Q042.datum153 hm0) ⟨34370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum154 (mem171 Elkies28.K28Q042.datum154 hm1) ⟨34371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum155 (mem171 Elkies28.K28Q042.datum155 hm2) ⟨34372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139377

namespace Row139378
local instance : Fact (Nat.Prime 408337) := ⟨Elkies28.K28Q042.datum158.prime⟩
noncomputable def split : SplitData 408337 where
  t0 := Elkies28.K28Q042.datum158.translatedRoot
  t1 := Elkies28.K28Q042.datum159.translatedRoot
  t2 := Elkies28.K28Q042.datum160.translatedRoot
  exponent := Elkies28.K28Q042.datum158.exponent
  root0 := Elkies28.K28Q042.datum158.root
  root1 := Elkies28.K28Q042.datum159.root
  root2 := Elkies28.K28Q042.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139378)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34375, by decide⟩ ⟨34376, by decide⟩ ⟨34377, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139378) = [(34375, 2), (34376, 2), (34377, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum158 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum159 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum160 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum158 (mem171 Elkies28.K28Q042.datum158 hm0) ⟨34375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum159 (mem171 Elkies28.K28Q042.datum159 hm1) ⟨34376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum160 (mem171 Elkies28.K28Q042.datum160 hm2) ⟨34377, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139378

namespace Row139379
local instance : Fact (Nat.Prime 408379) := ⟨Elkies28.K28Q042.datum163.prime⟩
noncomputable def split : SplitData 408379 where
  t0 := Elkies28.K28Q042.datum163.translatedRoot
  t1 := Elkies28.K28Q042.datum164.translatedRoot
  t2 := Elkies28.K28Q042.datum165.translatedRoot
  exponent := Elkies28.K28Q042.datum163.exponent
  root0 := Elkies28.K28Q042.datum163.root
  root1 := Elkies28.K28Q042.datum164.root
  root2 := Elkies28.K28Q042.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139379)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34380, by decide⟩ ⟨34381, by decide⟩ ⟨34382, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139379) = [(34380, 2), (34381, 2), (34382, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum163 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum164 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum165 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum163 (mem171 Elkies28.K28Q042.datum163 hm0) ⟨34380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum164 (mem171 Elkies28.K28Q042.datum164 hm1) ⟨34381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum165 (mem171 Elkies28.K28Q042.datum165 hm2) ⟨34382, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139379

namespace Row139380
local instance : Fact (Nat.Prime 408389) := ⟨Elkies28.K28Q042.datum166.prime⟩
noncomputable def split : SplitData 408389 where
  t0 := Elkies28.K28Q042.datum166.translatedRoot
  t1 := Elkies28.K28Q042.datum167.translatedRoot
  t2 := Elkies28.K28Q042.datum168.translatedRoot
  exponent := Elkies28.K28Q042.datum166.exponent
  root0 := Elkies28.K28Q042.datum166.root
  root1 := Elkies28.K28Q042.datum167.root
  root2 := Elkies28.K28Q042.datum168.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139380)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34383, by decide⟩ ⟨34384, by decide⟩ ⟨34385, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139380) = [(34383, 2), (34384, 2), (34385, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum166 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum167 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum168 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum166 (mem171 Elkies28.K28Q042.datum166 hm0) ⟨34383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum167 (mem171 Elkies28.K28Q042.datum167 hm1) ⟨34384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum168 (mem171 Elkies28.K28Q042.datum168 hm2) ⟨34385, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139380

namespace Row139381
local instance : Fact (Nat.Prime 408437) := ⟨Elkies28.K28Q042.datum173.prime⟩
noncomputable def split : SplitData 408437 where
  t0 := Elkies28.K28Q042.datum173.translatedRoot
  t1 := Elkies28.K28Q042.datum174.translatedRoot
  t2 := Elkies28.K28Q042.datum175.translatedRoot
  exponent := Elkies28.K28Q042.datum173.exponent
  root0 := Elkies28.K28Q042.datum173.root
  root1 := Elkies28.K28Q042.datum174.root
  root2 := Elkies28.K28Q042.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139381)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34390, by decide⟩ ⟨34391, by decide⟩ ⟨34392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139381) = [(34390, 2), (34391, 2), (34392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum173 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum174 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum175 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum173 (mem171 Elkies28.K28Q042.datum173 hm0) ⟨34390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum174 (mem171 Elkies28.K28Q042.datum174 hm1) ⟨34391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum175 (mem171 Elkies28.K28Q042.datum175 hm2) ⟨34392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139381

namespace Row139382
local instance : Fact (Nat.Prime 408533) := ⟨Elkies28.K28Q042.datum178.prime⟩
noncomputable def split : SplitData 408533 where
  t0 := Elkies28.K28Q042.datum178.translatedRoot
  t1 := Elkies28.K28Q042.datum179.translatedRoot
  t2 := Elkies28.K28Q042.datum180.translatedRoot
  exponent := Elkies28.K28Q042.datum178.exponent
  root0 := Elkies28.K28Q042.datum178.root
  root1 := Elkies28.K28Q042.datum179.root
  root2 := Elkies28.K28Q042.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139382)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34395, by decide⟩ ⟨34396, by decide⟩ ⟨34397, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139382) = [(34395, 2), (34396, 2), (34397, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum178 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum179 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum180 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum178 (mem171 Elkies28.K28Q042.datum178 hm0) ⟨34395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum179 (mem171 Elkies28.K28Q042.datum179 hm1) ⟨34396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum180 (mem171 Elkies28.K28Q042.datum180 hm2) ⟨34397, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139382

namespace Row139383
local instance : Fact (Nat.Prime 408539) := ⟨Elkies28.K28Q042.datum181.prime⟩
noncomputable def split : SplitData 408539 where
  t0 := Elkies28.K28Q042.datum181.translatedRoot
  t1 := Elkies28.K28Q042.datum182.translatedRoot
  t2 := Elkies28.K28Q042.datum183.translatedRoot
  exponent := Elkies28.K28Q042.datum181.exponent
  root0 := Elkies28.K28Q042.datum181.root
  root1 := Elkies28.K28Q042.datum182.root
  root2 := Elkies28.K28Q042.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139383)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34398, by decide⟩ ⟨34399, by decide⟩ ⟨34400, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139383) = [(34398, 2), (34399, 2), (34400, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum181 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum182 ∈ Elkies28.K28C171.rawData := by simp [Elkies28.K28C171.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum183 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum181 (mem171 Elkies28.K28Q042.datum181 hm0) ⟨34398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum182 (mem171 Elkies28.K28Q042.datum182 hm1) ⟨34399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum183 (mem172 Elkies28.K28Q042.datum183 hm2) ⟨34400, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139383

namespace Row139384
local instance : Fact (Nat.Prime 408659) := ⟨Elkies28.K28Q042.datum188.prime⟩
noncomputable def split : SplitData 408659 where
  t0 := Elkies28.K28Q042.datum188.translatedRoot
  t1 := Elkies28.K28Q042.datum189.translatedRoot
  t2 := Elkies28.K28Q042.datum190.translatedRoot
  exponent := Elkies28.K28Q042.datum188.exponent
  root0 := Elkies28.K28Q042.datum188.root
  root1 := Elkies28.K28Q042.datum189.root
  root2 := Elkies28.K28Q042.datum190.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139384)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34405, by decide⟩ ⟨34406, by decide⟩ ⟨34407, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139384) = [(34405, 2), (34406, 2), (34407, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum188 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum189 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum190 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum188 (mem172 Elkies28.K28Q042.datum188 hm0) ⟨34405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum189 (mem172 Elkies28.K28Q042.datum189 hm1) ⟨34406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum190 (mem172 Elkies28.K28Q042.datum190 hm2) ⟨34407, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139384

namespace Row139385
local instance : Fact (Nat.Prime 408719) := ⟨Elkies28.K28Q042.datum194.prime⟩
noncomputable def split : SplitData 408719 where
  t0 := Elkies28.K28Q042.datum194.translatedRoot
  t1 := Elkies28.K28Q042.datum195.translatedRoot
  t2 := Elkies28.K28Q042.datum196.translatedRoot
  exponent := Elkies28.K28Q042.datum194.exponent
  root0 := Elkies28.K28Q042.datum194.root
  root1 := Elkies28.K28Q042.datum195.root
  root2 := Elkies28.K28Q042.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139385)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34411, by decide⟩ ⟨34412, by decide⟩ ⟨34413, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139385) = [(34411, 2), (34412, 2), (34413, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum194 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum195 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum196 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum194 (mem172 Elkies28.K28Q042.datum194 hm0) ⟨34411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum195 (mem172 Elkies28.K28Q042.datum195 hm1) ⟨34412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum196 (mem172 Elkies28.K28Q042.datum196 hm2) ⟨34413, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139385

namespace Row139386
local instance : Fact (Nat.Prime 408763) := ⟨Elkies28.K28Q042.datum198.prime⟩
noncomputable def split : SplitData 408763 where
  t0 := Elkies28.K28Q042.datum198.translatedRoot
  t1 := Elkies28.K28Q042.datum199.translatedRoot
  t2 := Elkies28.K28Q042.datum200.translatedRoot
  exponent := Elkies28.K28Q042.datum198.exponent
  root0 := Elkies28.K28Q042.datum198.root
  root1 := Elkies28.K28Q042.datum199.root
  root2 := Elkies28.K28Q042.datum200.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139386)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34415, by decide⟩ ⟨34416, by decide⟩ ⟨34417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139386) = [(34415, 2), (34416, 2), (34417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum198 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum199 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum200 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum198 (mem172 Elkies28.K28Q042.datum198 hm0) ⟨34415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum199 (mem172 Elkies28.K28Q042.datum199 hm1) ⟨34416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum200 (mem172 Elkies28.K28Q042.datum200 hm2) ⟨34417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139386

namespace Row139387
local instance : Fact (Nat.Prime 408787) := ⟨Elkies28.K28Q042.datum203.prime⟩
noncomputable def split : SplitData 408787 where
  t0 := Elkies28.K28Q042.datum203.translatedRoot
  t1 := Elkies28.K28Q042.datum204.translatedRoot
  t2 := Elkies28.K28Q042.datum205.translatedRoot
  exponent := Elkies28.K28Q042.datum203.exponent
  root0 := Elkies28.K28Q042.datum203.root
  root1 := Elkies28.K28Q042.datum204.root
  root2 := Elkies28.K28Q042.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139387)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34420, by decide⟩ ⟨34421, by decide⟩ ⟨34422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139387) = [(34420, 2), (34421, 2), (34422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum203 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum204 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum205 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum203 (mem172 Elkies28.K28Q042.datum203 hm0) ⟨34420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum204 (mem172 Elkies28.K28Q042.datum204 hm1) ⟨34421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum205 (mem172 Elkies28.K28Q042.datum205 hm2) ⟨34422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139387

namespace Row139388
local instance : Fact (Nat.Prime 408923) := ⟨Elkies28.K28Q042.datum211.prime⟩
noncomputable def split : SplitData 408923 where
  t0 := Elkies28.K28Q042.datum211.translatedRoot
  t1 := Elkies28.K28Q042.datum212.translatedRoot
  t2 := Elkies28.K28Q042.datum213.translatedRoot
  exponent := Elkies28.K28Q042.datum211.exponent
  root0 := Elkies28.K28Q042.datum211.root
  root1 := Elkies28.K28Q042.datum212.root
  root2 := Elkies28.K28Q042.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139388)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34428, by decide⟩ ⟨34429, by decide⟩ ⟨34430, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139388) = [(34428, 2), (34429, 2), (34430, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum211 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum212 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum213 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum211 (mem172 Elkies28.K28Q042.datum211 hm0) ⟨34428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum212 (mem172 Elkies28.K28Q042.datum212 hm1) ⟨34429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum213 (mem172 Elkies28.K28Q042.datum213 hm2) ⟨34430, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139388

namespace Row139389
local instance : Fact (Nat.Prime 409187) := ⟨Elkies28.K28Q042.datum224.prime⟩
noncomputable def split : SplitData 409187 where
  t0 := Elkies28.K28Q042.datum224.translatedRoot
  t1 := Elkies28.K28Q042.datum225.translatedRoot
  t2 := Elkies28.K28Q042.datum226.translatedRoot
  exponent := Elkies28.K28Q042.datum224.exponent
  root0 := Elkies28.K28Q042.datum224.root
  root1 := Elkies28.K28Q042.datum225.root
  root2 := Elkies28.K28Q042.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139389)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34441, by decide⟩ ⟨34442, by decide⟩ ⟨34443, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139389) = [(34441, 2), (34442, 2), (34443, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum224 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum225 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum226 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum224 (mem172 Elkies28.K28Q042.datum224 hm0) ⟨34441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum225 (mem172 Elkies28.K28Q042.datum225 hm1) ⟨34442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum226 (mem172 Elkies28.K28Q042.datum226 hm2) ⟨34443, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139389

namespace Row139390
local instance : Fact (Nat.Prime 409217) := ⟨Elkies28.K28Q042.datum227.prime⟩
noncomputable def split : SplitData 409217 where
  t0 := Elkies28.K28Q042.datum227.translatedRoot
  t1 := Elkies28.K28Q042.datum228.translatedRoot
  t2 := Elkies28.K28Q042.datum229.translatedRoot
  exponent := Elkies28.K28Q042.datum227.exponent
  root0 := Elkies28.K28Q042.datum227.root
  root1 := Elkies28.K28Q042.datum228.root
  root2 := Elkies28.K28Q042.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139390)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34444, by decide⟩ ⟨34445, by decide⟩ ⟨34446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139390) = [(34444, 2), (34445, 2), (34446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum227 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum228 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum229 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum227 (mem172 Elkies28.K28Q042.datum227 hm0) ⟨34444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum228 (mem172 Elkies28.K28Q042.datum228 hm1) ⟨34445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum229 (mem172 Elkies28.K28Q042.datum229 hm2) ⟨34446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139390

namespace Row139391
local instance : Fact (Nat.Prime 409261) := ⟨Elkies28.K28Q042.datum232.prime⟩
noncomputable def split : SplitData 409261 where
  t0 := Elkies28.K28Q042.datum232.translatedRoot
  t1 := Elkies28.K28Q042.datum233.translatedRoot
  t2 := Elkies28.K28Q042.datum234.translatedRoot
  exponent := Elkies28.K28Q042.datum232.exponent
  root0 := Elkies28.K28Q042.datum232.root
  root1 := Elkies28.K28Q042.datum233.root
  root2 := Elkies28.K28Q042.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139391)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34449, by decide⟩ ⟨34450, by decide⟩ ⟨34451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139391) = [(34449, 2), (34450, 2), (34451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum232 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum233 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum234 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum232 (mem172 Elkies28.K28Q042.datum232 hm0) ⟨34449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum233 (mem172 Elkies28.K28Q042.datum233 hm1) ⟨34450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum234 (mem172 Elkies28.K28Q042.datum234 hm2) ⟨34451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139391

namespace Row139392
local instance : Fact (Nat.Prime 409291) := ⟨Elkies28.K28Q042.datum237.prime⟩
noncomputable def split : SplitData 409291 where
  t0 := Elkies28.K28Q042.datum237.translatedRoot
  t1 := Elkies28.K28Q042.datum238.translatedRoot
  t2 := Elkies28.K28Q042.datum239.translatedRoot
  exponent := Elkies28.K28Q042.datum237.exponent
  root0 := Elkies28.K28Q042.datum237.root
  root1 := Elkies28.K28Q042.datum238.root
  root2 := Elkies28.K28Q042.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139392)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34454, by decide⟩ ⟨34455, by decide⟩ ⟨34456, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139392) = [(34454, 2), (34455, 2), (34456, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum237 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum238 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum239 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum237 (mem172 Elkies28.K28Q042.datum237 hm0) ⟨34454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum238 (mem172 Elkies28.K28Q042.datum238 hm1) ⟨34455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum239 (mem172 Elkies28.K28Q042.datum239 hm2) ⟨34456, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139392

namespace Row139393
local instance : Fact (Nat.Prime 409333) := ⟨Elkies28.K28Q042.datum240.prime⟩
noncomputable def split : SplitData 409333 where
  t0 := Elkies28.K28Q042.datum240.translatedRoot
  t1 := Elkies28.K28Q042.datum241.translatedRoot
  t2 := Elkies28.K28Q042.datum242.translatedRoot
  exponent := Elkies28.K28Q042.datum240.exponent
  root0 := Elkies28.K28Q042.datum240.root
  root1 := Elkies28.K28Q042.datum241.root
  root2 := Elkies28.K28Q042.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139393)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34457, by decide⟩ ⟨34458, by decide⟩ ⟨34459, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139393) = [(34457, 2), (34458, 2), (34459, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum240 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum241 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum242 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum240 (mem172 Elkies28.K28Q042.datum240 hm0) ⟨34457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum241 (mem172 Elkies28.K28Q042.datum241 hm1) ⟨34458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum242 (mem172 Elkies28.K28Q042.datum242 hm2) ⟨34459, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139393

namespace Row139394
local instance : Fact (Nat.Prime 409349) := ⟨Elkies28.K28Q042.datum244.prime⟩
noncomputable def split : SplitData 409349 where
  t0 := Elkies28.K28Q042.datum244.translatedRoot
  t1 := Elkies28.K28Q042.datum245.translatedRoot
  t2 := Elkies28.K28Q042.datum246.translatedRoot
  exponent := Elkies28.K28Q042.datum244.exponent
  root0 := Elkies28.K28Q042.datum244.root
  root1 := Elkies28.K28Q042.datum245.root
  root2 := Elkies28.K28Q042.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139394)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34461, by decide⟩ ⟨34462, by decide⟩ ⟨34463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139394) = [(34461, 2), (34462, 2), (34463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum244 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum245 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum246 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum244 (mem172 Elkies28.K28Q042.datum244 hm0) ⟨34461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum245 (mem172 Elkies28.K28Q042.datum245 hm1) ⟨34462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum246 (mem172 Elkies28.K28Q042.datum246 hm2) ⟨34463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139394

namespace Row139395
local instance : Fact (Nat.Prime 409433) := ⟨Elkies28.K28Q042.datum251.prime⟩
noncomputable def split : SplitData 409433 where
  t0 := Elkies28.K28Q042.datum251.translatedRoot
  t1 := Elkies28.K28Q042.datum252.translatedRoot
  t2 := Elkies28.K28Q042.datum253.translatedRoot
  exponent := Elkies28.K28Q042.datum251.exponent
  root0 := Elkies28.K28Q042.datum251.root
  root1 := Elkies28.K28Q042.datum252.root
  root2 := Elkies28.K28Q042.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139395)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34468, by decide⟩ ⟨34469, by decide⟩ ⟨34470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139395) = [(34468, 2), (34469, 2), (34470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum251 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum252 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum253 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum251 (mem172 Elkies28.K28Q042.datum251 hm0) ⟨34468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum252 (mem172 Elkies28.K28Q042.datum252 hm1) ⟨34469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum253 (mem172 Elkies28.K28Q042.datum253 hm2) ⟨34470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139395

namespace Row139396
local instance : Fact (Nat.Prime 409463) := ⟨Elkies28.K28Q042.datum255.prime⟩
noncomputable def split : SplitData 409463 where
  t0 := Elkies28.K28Q042.datum255.translatedRoot
  t1 := Elkies28.K28Q042.datum256.translatedRoot
  t2 := Elkies28.K28Q042.datum257.translatedRoot
  exponent := Elkies28.K28Q042.datum255.exponent
  root0 := Elkies28.K28Q042.datum255.root
  root1 := Elkies28.K28Q042.datum256.root
  root2 := Elkies28.K28Q042.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139396)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34472, by decide⟩ ⟨34473, by decide⟩ ⟨34474, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139396) = [(34472, 2), (34473, 2), (34474, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum255 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum256 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum257 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum255 (mem172 Elkies28.K28Q042.datum255 hm0) ⟨34472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum256 (mem172 Elkies28.K28Q042.datum256 hm1) ⟨34473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum257 (mem172 Elkies28.K28Q042.datum257 hm2) ⟨34474, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139396

namespace Row139397
local instance : Fact (Nat.Prime 409573) := ⟨Elkies28.K28Q042.datum265.prime⟩
noncomputable def split : SplitData 409573 where
  t0 := Elkies28.K28Q042.datum265.translatedRoot
  t1 := Elkies28.K28Q042.datum266.translatedRoot
  t2 := Elkies28.K28Q042.datum267.translatedRoot
  exponent := Elkies28.K28Q042.datum265.exponent
  root0 := Elkies28.K28Q042.datum265.root
  root1 := Elkies28.K28Q042.datum266.root
  root2 := Elkies28.K28Q042.datum267.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139397)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34482, by decide⟩ ⟨34483, by decide⟩ ⟨34484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139397) = [(34482, 2), (34483, 2), (34484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum265 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum266 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum267 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum265 (mem172 Elkies28.K28Q042.datum265 hm0) ⟨34482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum266 (mem172 Elkies28.K28Q042.datum266 hm1) ⟨34483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum267 (mem172 Elkies28.K28Q042.datum267 hm2) ⟨34484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139397

namespace Row139398
local instance : Fact (Nat.Prime 409579) := ⟨Elkies28.K28Q042.datum268.prime⟩
noncomputable def split : SplitData 409579 where
  t0 := Elkies28.K28Q042.datum268.translatedRoot
  t1 := Elkies28.K28Q042.datum269.translatedRoot
  t2 := Elkies28.K28Q042.datum270.translatedRoot
  exponent := Elkies28.K28Q042.datum268.exponent
  root0 := Elkies28.K28Q042.datum268.root
  root1 := Elkies28.K28Q042.datum269.root
  root2 := Elkies28.K28Q042.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139398)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34485, by decide⟩ ⟨34486, by decide⟩ ⟨34487, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139398) = [(34485, 2), (34486, 2), (34487, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum268 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum269 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum270 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum268 (mem172 Elkies28.K28Q042.datum268 hm0) ⟨34485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum269 (mem172 Elkies28.K28Q042.datum269 hm1) ⟨34486, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum270 (mem172 Elkies28.K28Q042.datum270 hm2) ⟨34487, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139398

namespace Row139399
local instance : Fact (Nat.Prime 409589) := ⟨Elkies28.K28Q042.datum271.prime⟩
noncomputable def split : SplitData 409589 where
  t0 := Elkies28.K28Q042.datum271.translatedRoot
  t1 := Elkies28.K28Q042.datum272.translatedRoot
  t2 := Elkies28.K28Q042.datum273.translatedRoot
  exponent := Elkies28.K28Q042.datum271.exponent
  root0 := Elkies28.K28Q042.datum271.root
  root1 := Elkies28.K28Q042.datum272.root
  root2 := Elkies28.K28Q042.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139399)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34488, by decide⟩ ⟨34489, by decide⟩ ⟨34490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139399) = [(34488, 2), (34489, 2), (34490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum271 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum272 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum273 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum271 (mem172 Elkies28.K28Q042.datum271 hm0) ⟨34488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum272 (mem172 Elkies28.K28Q042.datum272 hm1) ⟨34489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum273 (mem172 Elkies28.K28Q042.datum273 hm2) ⟨34490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139399

namespace Row139400
local instance : Fact (Nat.Prime 409609) := ⟨Elkies28.K28Q042.datum274.prime⟩
noncomputable def split : SplitData 409609 where
  t0 := Elkies28.K28Q042.datum274.translatedRoot
  t1 := Elkies28.K28Q042.datum275.translatedRoot
  t2 := Elkies28.K28Q042.datum276.translatedRoot
  exponent := Elkies28.K28Q042.datum274.exponent
  root0 := Elkies28.K28Q042.datum274.root
  root1 := Elkies28.K28Q042.datum275.root
  root2 := Elkies28.K28Q042.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139400)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34491, by decide⟩ ⟨34492, by decide⟩ ⟨34493, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139400) = [(34491, 2), (34492, 2), (34493, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum274 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum275 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum276 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum274 (mem172 Elkies28.K28Q042.datum274 hm0) ⟨34491, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum275 (mem172 Elkies28.K28Q042.datum275 hm1) ⟨34492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum276 (mem172 Elkies28.K28Q042.datum276 hm2) ⟨34493, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139400

namespace Row139401
local instance : Fact (Nat.Prime 409691) := ⟨Elkies28.K28Q042.datum279.prime⟩
noncomputable def split : SplitData 409691 where
  t0 := Elkies28.K28Q042.datum279.translatedRoot
  t1 := Elkies28.K28Q042.datum280.translatedRoot
  t2 := Elkies28.K28Q042.datum281.translatedRoot
  exponent := Elkies28.K28Q042.datum279.exponent
  root0 := Elkies28.K28Q042.datum279.root
  root1 := Elkies28.K28Q042.datum280.root
  root2 := Elkies28.K28Q042.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139401)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34496, by decide⟩ ⟨34497, by decide⟩ ⟨34498, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139401) = [(34496, 2), (34497, 2), (34498, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum279 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum280 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum281 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum279 (mem172 Elkies28.K28Q042.datum279 hm0) ⟨34496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum280 (mem172 Elkies28.K28Q042.datum280 hm1) ⟨34497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum281 (mem172 Elkies28.K28Q042.datum281 hm2) ⟨34498, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139401

namespace Row139402
local instance : Fact (Nat.Prime 409831) := ⟨Elkies28.K28Q042.datum286.prime⟩
noncomputable def split : SplitData 409831 where
  t0 := Elkies28.K28Q042.datum286.translatedRoot
  t1 := Elkies28.K28Q042.datum287.translatedRoot
  t2 := Elkies28.K28Q042.datum288.translatedRoot
  exponent := Elkies28.K28Q042.datum286.exponent
  root0 := Elkies28.K28Q042.datum286.root
  root1 := Elkies28.K28Q042.datum287.root
  root2 := Elkies28.K28Q042.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139402)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34503, by decide⟩ ⟨34504, by decide⟩ ⟨34505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139402) = [(34503, 2), (34504, 2), (34505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum286 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum287 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum288 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum286 (mem172 Elkies28.K28Q042.datum286 hm0) ⟨34503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum287 (mem172 Elkies28.K28Q042.datum287 hm1) ⟨34504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum288 (mem172 Elkies28.K28Q042.datum288 hm2) ⟨34505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139402

namespace Row139403
local instance : Fact (Nat.Prime 409841) := ⟨Elkies28.K28Q042.datum289.prime⟩
noncomputable def split : SplitData 409841 where
  t0 := Elkies28.K28Q042.datum289.translatedRoot
  t1 := Elkies28.K28Q042.datum290.translatedRoot
  t2 := Elkies28.K28Q042.datum291.translatedRoot
  exponent := Elkies28.K28Q042.datum289.exponent
  root0 := Elkies28.K28Q042.datum289.root
  root1 := Elkies28.K28Q042.datum290.root
  root2 := Elkies28.K28Q042.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139403)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34506, by decide⟩ ⟨34507, by decide⟩ ⟨34508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139403) = [(34506, 2), (34507, 2), (34508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum289 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum290 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum291 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum289 (mem172 Elkies28.K28Q042.datum289 hm0) ⟨34506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum290 (mem172 Elkies28.K28Q042.datum290 hm1) ⟨34507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum291 (mem172 Elkies28.K28Q042.datum291 hm2) ⟨34508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139403

namespace Row139404
local instance : Fact (Nat.Prime 409867) := ⟨Elkies28.K28Q042.datum293.prime⟩
noncomputable def split : SplitData 409867 where
  t0 := Elkies28.K28Q042.datum293.translatedRoot
  t1 := Elkies28.K28Q042.datum294.translatedRoot
  t2 := Elkies28.K28Q042.datum295.translatedRoot
  exponent := Elkies28.K28Q042.datum293.exponent
  root0 := Elkies28.K28Q042.datum293.root
  root1 := Elkies28.K28Q042.datum294.root
  root2 := Elkies28.K28Q042.datum295.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139404)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34510, by decide⟩ ⟨34511, by decide⟩ ⟨34512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139404) = [(34510, 2), (34511, 2), (34512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum293 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum294 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum295 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum293 (mem172 Elkies28.K28Q042.datum293 hm0) ⟨34510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum294 (mem172 Elkies28.K28Q042.datum294 hm1) ⟨34511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum295 (mem172 Elkies28.K28Q042.datum295 hm2) ⟨34512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139404

namespace Row139405
local instance : Fact (Nat.Prime 409889) := ⟨Elkies28.K28Q042.datum297.prime⟩
noncomputable def split : SplitData 409889 where
  t0 := Elkies28.K28Q042.datum297.translatedRoot
  t1 := Elkies28.K28Q042.datum298.translatedRoot
  t2 := Elkies28.K28Q042.datum299.translatedRoot
  exponent := Elkies28.K28Q042.datum297.exponent
  root0 := Elkies28.K28Q042.datum297.root
  root1 := Elkies28.K28Q042.datum298.root
  root2 := Elkies28.K28Q042.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139405)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34514, by decide⟩ ⟨34515, by decide⟩ ⟨34516, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139405) = [(34514, 2), (34515, 2), (34516, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum297 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum298 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum299 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum297 (mem172 Elkies28.K28Q042.datum297 hm0) ⟨34514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum298 (mem172 Elkies28.K28Q042.datum298 hm1) ⟨34515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum299 (mem172 Elkies28.K28Q042.datum299 hm2) ⟨34516, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139405

namespace Row139406
local instance : Fact (Nat.Prime 409891) := ⟨Elkies28.K28Q042.datum300.prime⟩
noncomputable def split : SplitData 409891 where
  t0 := Elkies28.K28Q042.datum300.translatedRoot
  t1 := Elkies28.K28Q042.datum301.translatedRoot
  t2 := Elkies28.K28Q042.datum302.translatedRoot
  exponent := Elkies28.K28Q042.datum300.exponent
  root0 := Elkies28.K28Q042.datum300.root
  root1 := Elkies28.K28Q042.datum301.root
  root2 := Elkies28.K28Q042.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139406)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34517, by decide⟩ ⟨34518, by decide⟩ ⟨34519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139406) = [(34517, 2), (34518, 2), (34519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum300 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum301 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum302 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum300 (mem172 Elkies28.K28Q042.datum300 hm0) ⟨34517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum301 (mem172 Elkies28.K28Q042.datum301 hm1) ⟨34518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum302 (mem172 Elkies28.K28Q042.datum302 hm2) ⟨34519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139406

namespace Row139407
local instance : Fact (Nat.Prime 409901) := ⟨Elkies28.K28Q042.datum304.prime⟩
noncomputable def split : SplitData 409901 where
  t0 := Elkies28.K28Q042.datum304.translatedRoot
  t1 := Elkies28.K28Q042.datum305.translatedRoot
  t2 := Elkies28.K28Q042.datum306.translatedRoot
  exponent := Elkies28.K28Q042.datum304.exponent
  root0 := Elkies28.K28Q042.datum304.root
  root1 := Elkies28.K28Q042.datum305.root
  root2 := Elkies28.K28Q042.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139407)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34521, by decide⟩ ⟨34522, by decide⟩ ⟨34523, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139407) = [(34521, 2), (34522, 2), (34523, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum304 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum305 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum306 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum304 (mem172 Elkies28.K28Q042.datum304 hm0) ⟨34521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum305 (mem172 Elkies28.K28Q042.datum305 hm1) ⟨34522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum306 (mem172 Elkies28.K28Q042.datum306 hm2) ⟨34523, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139407

namespace Row139408
local instance : Fact (Nat.Prime 409951) := ⟨Elkies28.K28Q042.datum310.prime⟩
noncomputable def split : SplitData 409951 where
  t0 := Elkies28.K28Q042.datum310.translatedRoot
  t1 := Elkies28.K28Q042.datum311.translatedRoot
  t2 := Elkies28.K28Q042.datum312.translatedRoot
  exponent := Elkies28.K28Q042.datum310.exponent
  root0 := Elkies28.K28Q042.datum310.root
  root1 := Elkies28.K28Q042.datum311.root
  root2 := Elkies28.K28Q042.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139408)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34527, by decide⟩ ⟨34528, by decide⟩ ⟨34529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139408) = [(34527, 2), (34528, 2), (34529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum310 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum311 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum312 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum310 (mem172 Elkies28.K28Q042.datum310 hm0) ⟨34527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum311 (mem172 Elkies28.K28Q042.datum311 hm1) ⟨34528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum312 (mem172 Elkies28.K28Q042.datum312 hm2) ⟨34529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139408

namespace Row139409
local instance : Fact (Nat.Prime 410087) := ⟨Elkies28.K28Q042.datum318.prime⟩
noncomputable def split : SplitData 410087 where
  t0 := Elkies28.K28Q042.datum318.translatedRoot
  t1 := Elkies28.K28Q042.datum319.translatedRoot
  t2 := Elkies28.K28Q042.datum320.translatedRoot
  exponent := Elkies28.K28Q042.datum318.exponent
  root0 := Elkies28.K28Q042.datum318.root
  root1 := Elkies28.K28Q042.datum319.root
  root2 := Elkies28.K28Q042.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139409)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34535, by decide⟩ ⟨34536, by decide⟩ ⟨34537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139409) = [(34535, 2), (34536, 2), (34537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum318 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum319 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum320 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum318 (mem172 Elkies28.K28Q042.datum318 hm0) ⟨34535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum319 (mem172 Elkies28.K28Q042.datum319 hm1) ⟨34536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum320 (mem172 Elkies28.K28Q042.datum320 hm2) ⟨34537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139409

namespace Row139410
local instance : Fact (Nat.Prime 410117) := ⟨Elkies28.K28Q042.datum322.prime⟩
noncomputable def split : SplitData 410117 where
  t0 := Elkies28.K28Q042.datum322.translatedRoot
  t1 := Elkies28.K28Q042.datum323.translatedRoot
  t2 := Elkies28.K28Q042.datum324.translatedRoot
  exponent := Elkies28.K28Q042.datum322.exponent
  root0 := Elkies28.K28Q042.datum322.root
  root1 := Elkies28.K28Q042.datum323.root
  root2 := Elkies28.K28Q042.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139410)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34539, by decide⟩ ⟨34540, by decide⟩ ⟨34541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139410) = [(34539, 2), (34540, 2), (34541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum322 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum323 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum324 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum322 (mem172 Elkies28.K28Q042.datum322 hm0) ⟨34539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum323 (mem172 Elkies28.K28Q042.datum323 hm1) ⟨34540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum324 (mem172 Elkies28.K28Q042.datum324 hm2) ⟨34541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139410

namespace Row139411
local instance : Fact (Nat.Prime 410149) := ⟨Elkies28.K28Q042.datum328.prime⟩
noncomputable def split : SplitData 410149 where
  t0 := Elkies28.K28Q042.datum328.translatedRoot
  t1 := Elkies28.K28Q042.datum329.translatedRoot
  t2 := Elkies28.K28Q042.datum330.translatedRoot
  exponent := Elkies28.K28Q042.datum328.exponent
  root0 := Elkies28.K28Q042.datum328.root
  root1 := Elkies28.K28Q042.datum329.root
  root2 := Elkies28.K28Q042.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139411)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34545, by decide⟩ ⟨34546, by decide⟩ ⟨34547, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139411) = [(34545, 2), (34546, 2), (34547, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum328 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum329 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum330 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum328 (mem172 Elkies28.K28Q042.datum328 hm0) ⟨34545, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum329 (mem172 Elkies28.K28Q042.datum329 hm1) ⟨34546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum330 (mem172 Elkies28.K28Q042.datum330 hm2) ⟨34547, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139411

namespace Row139412
local instance : Fact (Nat.Prime 410233) := ⟨Elkies28.K28Q042.datum331.prime⟩
noncomputable def split : SplitData 410233 where
  t0 := Elkies28.K28Q042.datum331.translatedRoot
  t1 := Elkies28.K28Q042.datum332.translatedRoot
  t2 := Elkies28.K28Q042.datum333.translatedRoot
  exponent := Elkies28.K28Q042.datum331.exponent
  root0 := Elkies28.K28Q042.datum331.root
  root1 := Elkies28.K28Q042.datum332.root
  root2 := Elkies28.K28Q042.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139412)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34548, by decide⟩ ⟨34549, by decide⟩ ⟨34550, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139412) = [(34548, 2), (34549, 2), (34550, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum331 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum332 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum333 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum331 (mem172 Elkies28.K28Q042.datum331 hm0) ⟨34548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum332 (mem172 Elkies28.K28Q042.datum332 hm1) ⟨34549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum333 (mem172 Elkies28.K28Q042.datum333 hm2) ⟨34550, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139412

namespace Row139413
local instance : Fact (Nat.Prime 410411) := ⟨Elkies28.K28Q042.datum343.prime⟩
noncomputable def split : SplitData 410411 where
  t0 := Elkies28.K28Q042.datum343.translatedRoot
  t1 := Elkies28.K28Q042.datum344.translatedRoot
  t2 := Elkies28.K28Q042.datum345.translatedRoot
  exponent := Elkies28.K28Q042.datum343.exponent
  root0 := Elkies28.K28Q042.datum343.root
  root1 := Elkies28.K28Q042.datum344.root
  root2 := Elkies28.K28Q042.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139413)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34560, by decide⟩ ⟨34561, by decide⟩ ⟨34562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139413) = [(34560, 2), (34561, 2), (34562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum343 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum344 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum345 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum343 (mem172 Elkies28.K28Q042.datum343 hm0) ⟨34560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum344 (mem172 Elkies28.K28Q042.datum344 hm1) ⟨34561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum345 (mem172 Elkies28.K28Q042.datum345 hm2) ⟨34562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139413

namespace Row139414
local instance : Fact (Nat.Prime 410453) := ⟨Elkies28.K28Q042.datum347.prime⟩
noncomputable def split : SplitData 410453 where
  t0 := Elkies28.K28Q042.datum347.translatedRoot
  t1 := Elkies28.K28Q042.datum348.translatedRoot
  t2 := Elkies28.K28Q042.datum349.translatedRoot
  exponent := Elkies28.K28Q042.datum347.exponent
  root0 := Elkies28.K28Q042.datum347.root
  root1 := Elkies28.K28Q042.datum348.root
  root2 := Elkies28.K28Q042.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139414)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34564, by decide⟩ ⟨34565, by decide⟩ ⟨34566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139414) = [(34564, 2), (34565, 2), (34566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum347 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum348 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum349 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum347 (mem172 Elkies28.K28Q042.datum347 hm0) ⟨34564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum348 (mem172 Elkies28.K28Q042.datum348 hm1) ⟨34565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum349 (mem172 Elkies28.K28Q042.datum349 hm2) ⟨34566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139414

namespace Row139415
local instance : Fact (Nat.Prime 410491) := ⟨Elkies28.K28Q042.datum353.prime⟩
noncomputable def split : SplitData 410491 where
  t0 := Elkies28.K28Q042.datum353.translatedRoot
  t1 := Elkies28.K28Q042.datum354.translatedRoot
  t2 := Elkies28.K28Q042.datum355.translatedRoot
  exponent := Elkies28.K28Q042.datum353.exponent
  root0 := Elkies28.K28Q042.datum353.root
  root1 := Elkies28.K28Q042.datum354.root
  root2 := Elkies28.K28Q042.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139415)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34570, by decide⟩ ⟨34571, by decide⟩ ⟨34572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139415) = [(34570, 2), (34571, 2), (34572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum353 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum354 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum355 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum353 (mem172 Elkies28.K28Q042.datum353 hm0) ⟨34570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum354 (mem172 Elkies28.K28Q042.datum354 hm1) ⟨34571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum355 (mem172 Elkies28.K28Q042.datum355 hm2) ⟨34572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139415

namespace Row139416
local instance : Fact (Nat.Prime 410513) := ⟨Elkies28.K28Q042.datum356.prime⟩
noncomputable def split : SplitData 410513 where
  t0 := Elkies28.K28Q042.datum356.translatedRoot
  t1 := Elkies28.K28Q042.datum357.translatedRoot
  t2 := Elkies28.K28Q042.datum358.translatedRoot
  exponent := Elkies28.K28Q042.datum356.exponent
  root0 := Elkies28.K28Q042.datum356.root
  root1 := Elkies28.K28Q042.datum357.root
  root2 := Elkies28.K28Q042.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139416)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34573, by decide⟩ ⟨34574, by decide⟩ ⟨34575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139416) = [(34573, 2), (34574, 2), (34575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum356 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum357 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum358 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum356 (mem172 Elkies28.K28Q042.datum356 hm0) ⟨34573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum357 (mem172 Elkies28.K28Q042.datum357 hm1) ⟨34574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum358 (mem172 Elkies28.K28Q042.datum358 hm2) ⟨34575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139416

namespace Row139417
local instance : Fact (Nat.Prime 410519) := ⟨Elkies28.K28Q042.datum359.prime⟩
noncomputable def split : SplitData 410519 where
  t0 := Elkies28.K28Q042.datum359.translatedRoot
  t1 := Elkies28.K28Q042.datum360.translatedRoot
  t2 := Elkies28.K28Q042.datum361.translatedRoot
  exponent := Elkies28.K28Q042.datum359.exponent
  root0 := Elkies28.K28Q042.datum359.root
  root1 := Elkies28.K28Q042.datum360.root
  root2 := Elkies28.K28Q042.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139417)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34576, by decide⟩ ⟨34577, by decide⟩ ⟨34578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139417) = [(34576, 2), (34577, 2), (34578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum359 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum360 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum361 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum359 (mem172 Elkies28.K28Q042.datum359 hm0) ⟨34576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum360 (mem172 Elkies28.K28Q042.datum360 hm1) ⟨34577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum361 (mem172 Elkies28.K28Q042.datum361 hm2) ⟨34578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139417

namespace Row139418
local instance : Fact (Nat.Prime 410587) := ⟨Elkies28.K28Q042.datum363.prime⟩
noncomputable def split : SplitData 410587 where
  t0 := Elkies28.K28Q042.datum363.translatedRoot
  t1 := Elkies28.K28Q042.datum364.translatedRoot
  t2 := Elkies28.K28Q042.datum365.translatedRoot
  exponent := Elkies28.K28Q042.datum363.exponent
  root0 := Elkies28.K28Q042.datum363.root
  root1 := Elkies28.K28Q042.datum364.root
  root2 := Elkies28.K28Q042.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139418)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34580, by decide⟩ ⟨34581, by decide⟩ ⟨34582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139418) = [(34580, 2), (34581, 2), (34582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum363 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum364 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum365 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum363 (mem172 Elkies28.K28Q042.datum363 hm0) ⟨34580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum364 (mem172 Elkies28.K28Q042.datum364 hm1) ⟨34581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum365 (mem172 Elkies28.K28Q042.datum365 hm2) ⟨34582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139418

namespace Row139419
local instance : Fact (Nat.Prime 410759) := ⟨Elkies28.K28Q042.datum374.prime⟩
noncomputable def split : SplitData 410759 where
  t0 := Elkies28.K28Q042.datum374.translatedRoot
  t1 := Elkies28.K28Q042.datum375.translatedRoot
  t2 := Elkies28.K28Q042.datum376.translatedRoot
  exponent := Elkies28.K28Q042.datum374.exponent
  root0 := Elkies28.K28Q042.datum374.root
  root1 := Elkies28.K28Q042.datum375.root
  root2 := Elkies28.K28Q042.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139419)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34591, by decide⟩ ⟨34592, by decide⟩ ⟨34593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139419) = [(34591, 2), (34592, 2), (34593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum374 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum375 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum376 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum374 (mem172 Elkies28.K28Q042.datum374 hm0) ⟨34591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum375 (mem172 Elkies28.K28Q042.datum375 hm1) ⟨34592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum376 (mem172 Elkies28.K28Q042.datum376 hm2) ⟨34593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139419

namespace Row139420
local instance : Fact (Nat.Prime 410807) := ⟨Elkies28.K28Q042.datum380.prime⟩
noncomputable def split : SplitData 410807 where
  t0 := Elkies28.K28Q042.datum380.translatedRoot
  t1 := Elkies28.K28Q042.datum381.translatedRoot
  t2 := Elkies28.K28Q042.datum382.translatedRoot
  exponent := Elkies28.K28Q042.datum380.exponent
  root0 := Elkies28.K28Q042.datum380.root
  root1 := Elkies28.K28Q042.datum381.root
  root2 := Elkies28.K28Q042.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139420)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34597, by decide⟩ ⟨34598, by decide⟩ ⟨34599, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139420) = [(34597, 2), (34598, 2), (34599, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum380 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum381 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum382 ∈ Elkies28.K28C172.rawData := by simp [Elkies28.K28C172.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum380 (mem172 Elkies28.K28Q042.datum380 hm0) ⟨34597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum381 (mem172 Elkies28.K28Q042.datum381 hm1) ⟨34598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum382 (mem172 Elkies28.K28Q042.datum382 hm2) ⟨34599, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139420

namespace Row139421
local instance : Fact (Nat.Prime 410999) := ⟨Elkies28.K28Q042.datum389.prime⟩
noncomputable def split : SplitData 410999 where
  t0 := Elkies28.K28Q042.datum389.translatedRoot
  t1 := Elkies28.K28Q042.datum390.translatedRoot
  t2 := Elkies28.K28Q042.datum391.translatedRoot
  exponent := Elkies28.K28Q042.datum389.exponent
  root0 := Elkies28.K28Q042.datum389.root
  root1 := Elkies28.K28Q042.datum390.root
  root2 := Elkies28.K28Q042.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139421)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34606, by decide⟩ ⟨34607, by decide⟩ ⟨34608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139421) = [(34606, 2), (34607, 2), (34608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum389 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum390 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum391 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum389 (mem173 Elkies28.K28Q042.datum389 hm0) ⟨34606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum390 (mem173 Elkies28.K28Q042.datum390 hm1) ⟨34607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum391 (mem173 Elkies28.K28Q042.datum391 hm2) ⟨34608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139421

namespace Row139422
local instance : Fact (Nat.Prime 411031) := ⟨Elkies28.K28Q042.datum395.prime⟩
noncomputable def split : SplitData 411031 where
  t0 := Elkies28.K28Q042.datum395.translatedRoot
  t1 := Elkies28.K28Q042.datum396.translatedRoot
  t2 := Elkies28.K28Q042.datum397.translatedRoot
  exponent := Elkies28.K28Q042.datum395.exponent
  root0 := Elkies28.K28Q042.datum395.root
  root1 := Elkies28.K28Q042.datum396.root
  root2 := Elkies28.K28Q042.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139422)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34612, by decide⟩ ⟨34613, by decide⟩ ⟨34614, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139422) = [(34612, 2), (34613, 2), (34614, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum395 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum396 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum397 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum395 (mem173 Elkies28.K28Q042.datum395 hm0) ⟨34612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum396 (mem173 Elkies28.K28Q042.datum396 hm1) ⟨34613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q042.datum397 (mem173 Elkies28.K28Q042.datum397 hm2) ⟨34614, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139422

namespace Row139423
local instance : Fact (Nat.Prime 411067) := ⟨Elkies28.K28Q042.datum399.prime⟩
noncomputable def split : SplitData 411067 where
  t0 := Elkies28.K28Q042.datum399.translatedRoot
  t1 := Elkies28.K28Q043.datum000.translatedRoot
  t2 := Elkies28.K28Q043.datum001.translatedRoot
  exponent := Elkies28.K28Q042.datum399.exponent
  root0 := Elkies28.K28Q042.datum399.root
  root1 := Elkies28.K28Q043.datum000.root
  root2 := Elkies28.K28Q043.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139423)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34616, by decide⟩ ⟨34617, by decide⟩ ⟨34618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139423) = [(34616, 2), (34617, 2), (34618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q042.datum399 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum000 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum001 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q042.datum399 (mem173 Elkies28.K28Q042.datum399 hm0) ⟨34616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum000 (mem173 Elkies28.K28Q043.datum000 hm1) ⟨34617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum001 (mem173 Elkies28.K28Q043.datum001 hm2) ⟨34618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139423

namespace Row139424
local instance : Fact (Nat.Prime 411167) := ⟨Elkies28.K28Q043.datum007.prime⟩
noncomputable def split : SplitData 411167 where
  t0 := Elkies28.K28Q043.datum007.translatedRoot
  t1 := Elkies28.K28Q043.datum008.translatedRoot
  t2 := Elkies28.K28Q043.datum009.translatedRoot
  exponent := Elkies28.K28Q043.datum007.exponent
  root0 := Elkies28.K28Q043.datum007.root
  root1 := Elkies28.K28Q043.datum008.root
  root2 := Elkies28.K28Q043.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139424)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34624, by decide⟩ ⟨34625, by decide⟩ ⟨34626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139424) = [(34624, 2), (34625, 2), (34626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum007 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum008 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum009 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum007 (mem173 Elkies28.K28Q043.datum007 hm0) ⟨34624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum008 (mem173 Elkies28.K28Q043.datum008 hm1) ⟨34625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum009 (mem173 Elkies28.K28Q043.datum009 hm2) ⟨34626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139424

namespace Row139425
local instance : Fact (Nat.Prime 411251) := ⟨Elkies28.K28Q043.datum013.prime⟩
noncomputable def split : SplitData 411251 where
  t0 := Elkies28.K28Q043.datum013.translatedRoot
  t1 := Elkies28.K28Q043.datum014.translatedRoot
  t2 := Elkies28.K28Q043.datum015.translatedRoot
  exponent := Elkies28.K28Q043.datum013.exponent
  root0 := Elkies28.K28Q043.datum013.root
  root1 := Elkies28.K28Q043.datum014.root
  root2 := Elkies28.K28Q043.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139425)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34630, by decide⟩ ⟨34631, by decide⟩ ⟨34632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139425) = [(34630, 2), (34631, 2), (34632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum013 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum014 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum015 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum013 (mem173 Elkies28.K28Q043.datum013 hm0) ⟨34630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum014 (mem173 Elkies28.K28Q043.datum014 hm1) ⟨34631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum015 (mem173 Elkies28.K28Q043.datum015 hm2) ⟨34632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139425

namespace Row139426
local instance : Fact (Nat.Prime 411347) := ⟨Elkies28.K28Q043.datum019.prime⟩
noncomputable def split : SplitData 411347 where
  t0 := Elkies28.K28Q043.datum019.translatedRoot
  t1 := Elkies28.K28Q043.datum020.translatedRoot
  t2 := Elkies28.K28Q043.datum021.translatedRoot
  exponent := Elkies28.K28Q043.datum019.exponent
  root0 := Elkies28.K28Q043.datum019.root
  root1 := Elkies28.K28Q043.datum020.root
  root2 := Elkies28.K28Q043.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139426)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34636, by decide⟩ ⟨34637, by decide⟩ ⟨34638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139426) = [(34636, 2), (34637, 2), (34638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum019 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum020 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum021 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum019 (mem173 Elkies28.K28Q043.datum019 hm0) ⟨34636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum020 (mem173 Elkies28.K28Q043.datum020 hm1) ⟨34637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum021 (mem173 Elkies28.K28Q043.datum021 hm2) ⟨34638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139426

namespace Row139427
local instance : Fact (Nat.Prime 411371) := ⟨Elkies28.K28Q043.datum023.prime⟩
noncomputable def split : SplitData 411371 where
  t0 := Elkies28.K28Q043.datum023.translatedRoot
  t1 := Elkies28.K28Q043.datum024.translatedRoot
  t2 := Elkies28.K28Q043.datum025.translatedRoot
  exponent := Elkies28.K28Q043.datum023.exponent
  root0 := Elkies28.K28Q043.datum023.root
  root1 := Elkies28.K28Q043.datum024.root
  root2 := Elkies28.K28Q043.datum025.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139427)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34640, by decide⟩ ⟨34641, by decide⟩ ⟨34642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139427) = [(34640, 2), (34641, 2), (34642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum023 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum024 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum025 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum023 (mem173 Elkies28.K28Q043.datum023 hm0) ⟨34640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum024 (mem173 Elkies28.K28Q043.datum024 hm1) ⟨34641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum025 (mem173 Elkies28.K28Q043.datum025 hm2) ⟨34642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139427

namespace Row139428
local instance : Fact (Nat.Prime 411443) := ⟨Elkies28.K28Q043.datum029.prime⟩
noncomputable def split : SplitData 411443 where
  t0 := Elkies28.K28Q043.datum029.translatedRoot
  t1 := Elkies28.K28Q043.datum030.translatedRoot
  t2 := Elkies28.K28Q043.datum031.translatedRoot
  exponent := Elkies28.K28Q043.datum029.exponent
  root0 := Elkies28.K28Q043.datum029.root
  root1 := Elkies28.K28Q043.datum030.root
  root2 := Elkies28.K28Q043.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139428)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34646, by decide⟩ ⟨34647, by decide⟩ ⟨34648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139428) = [(34646, 2), (34647, 2), (34648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum029 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum030 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum031 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum029 (mem173 Elkies28.K28Q043.datum029 hm0) ⟨34646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum030 (mem173 Elkies28.K28Q043.datum030 hm1) ⟨34647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum031 (mem173 Elkies28.K28Q043.datum031 hm2) ⟨34648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139428

namespace Row139429
local instance : Fact (Nat.Prime 411667) := ⟨Elkies28.K28Q043.datum046.prime⟩
noncomputable def split : SplitData 411667 where
  t0 := Elkies28.K28Q043.datum046.translatedRoot
  t1 := Elkies28.K28Q043.datum047.translatedRoot
  t2 := Elkies28.K28Q043.datum048.translatedRoot
  exponent := Elkies28.K28Q043.datum046.exponent
  root0 := Elkies28.K28Q043.datum046.root
  root1 := Elkies28.K28Q043.datum047.root
  root2 := Elkies28.K28Q043.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139429)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34663, by decide⟩ ⟨34664, by decide⟩ ⟨34665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139429) = [(34663, 2), (34664, 2), (34665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum046 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum047 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum048 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum046 (mem173 Elkies28.K28Q043.datum046 hm0) ⟨34663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum047 (mem173 Elkies28.K28Q043.datum047 hm1) ⟨34664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum048 (mem173 Elkies28.K28Q043.datum048 hm2) ⟨34665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139429

namespace Row139430
local instance : Fact (Nat.Prime 411709) := ⟨Elkies28.K28Q043.datum052.prime⟩
noncomputable def split : SplitData 411709 where
  t0 := Elkies28.K28Q043.datum052.translatedRoot
  t1 := Elkies28.K28Q043.datum053.translatedRoot
  t2 := Elkies28.K28Q043.datum054.translatedRoot
  exponent := Elkies28.K28Q043.datum052.exponent
  root0 := Elkies28.K28Q043.datum052.root
  root1 := Elkies28.K28Q043.datum053.root
  root2 := Elkies28.K28Q043.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139430)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34669, by decide⟩ ⟨34670, by decide⟩ ⟨34671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139430) = [(34669, 2), (34670, 2), (34671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum052 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum053 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum054 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum052 (mem173 Elkies28.K28Q043.datum052 hm0) ⟨34669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum053 (mem173 Elkies28.K28Q043.datum053 hm1) ⟨34670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum054 (mem173 Elkies28.K28Q043.datum054 hm2) ⟨34671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139430

namespace Row139431
local instance : Fact (Nat.Prime 411739) := ⟨Elkies28.K28Q043.datum056.prime⟩
noncomputable def split : SplitData 411739 where
  t0 := Elkies28.K28Q043.datum056.translatedRoot
  t1 := Elkies28.K28Q043.datum057.translatedRoot
  t2 := Elkies28.K28Q043.datum058.translatedRoot
  exponent := Elkies28.K28Q043.datum056.exponent
  root0 := Elkies28.K28Q043.datum056.root
  root1 := Elkies28.K28Q043.datum057.root
  root2 := Elkies28.K28Q043.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139431)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34673, by decide⟩ ⟨34674, by decide⟩ ⟨34675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139431) = [(34673, 2), (34674, 2), (34675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum056 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum057 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum058 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum056 (mem173 Elkies28.K28Q043.datum056 hm0) ⟨34673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum057 (mem173 Elkies28.K28Q043.datum057 hm1) ⟨34674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum058 (mem173 Elkies28.K28Q043.datum058 hm2) ⟨34675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139431

namespace Row139432
local instance : Fact (Nat.Prime 411821) := ⟨Elkies28.K28Q043.datum063.prime⟩
noncomputable def split : SplitData 411821 where
  t0 := Elkies28.K28Q043.datum063.translatedRoot
  t1 := Elkies28.K28Q043.datum064.translatedRoot
  t2 := Elkies28.K28Q043.datum065.translatedRoot
  exponent := Elkies28.K28Q043.datum063.exponent
  root0 := Elkies28.K28Q043.datum063.root
  root1 := Elkies28.K28Q043.datum064.root
  root2 := Elkies28.K28Q043.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139432)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34680, by decide⟩ ⟨34681, by decide⟩ ⟨34682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139432) = [(34680, 2), (34681, 2), (34682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum063 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum064 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum065 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum063 (mem173 Elkies28.K28Q043.datum063 hm0) ⟨34680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum064 (mem173 Elkies28.K28Q043.datum064 hm1) ⟨34681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum065 (mem173 Elkies28.K28Q043.datum065 hm2) ⟨34682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139432

namespace Row139433
local instance : Fact (Nat.Prime 411833) := ⟨Elkies28.K28Q043.datum067.prime⟩
noncomputable def split : SplitData 411833 where
  t0 := Elkies28.K28Q043.datum067.translatedRoot
  t1 := Elkies28.K28Q043.datum068.translatedRoot
  t2 := Elkies28.K28Q043.datum069.translatedRoot
  exponent := Elkies28.K28Q043.datum067.exponent
  root0 := Elkies28.K28Q043.datum067.root
  root1 := Elkies28.K28Q043.datum068.root
  root2 := Elkies28.K28Q043.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139433)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34684, by decide⟩ ⟨34685, by decide⟩ ⟨34686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139433) = [(34684, 2), (34685, 2), (34686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum067 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum068 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum069 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum067 (mem173 Elkies28.K28Q043.datum067 hm0) ⟨34684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum068 (mem173 Elkies28.K28Q043.datum068 hm1) ⟨34685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum069 (mem173 Elkies28.K28Q043.datum069 hm2) ⟨34686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139433

namespace Row139434
local instance : Fact (Nat.Prime 411919) := ⟨Elkies28.K28Q043.datum071.prime⟩
noncomputable def split : SplitData 411919 where
  t0 := Elkies28.K28Q043.datum071.translatedRoot
  t1 := Elkies28.K28Q043.datum072.translatedRoot
  t2 := Elkies28.K28Q043.datum073.translatedRoot
  exponent := Elkies28.K28Q043.datum071.exponent
  root0 := Elkies28.K28Q043.datum071.root
  root1 := Elkies28.K28Q043.datum072.root
  root2 := Elkies28.K28Q043.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139434)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34688, by decide⟩ ⟨34689, by decide⟩ ⟨34690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139434) = [(34688, 2), (34689, 2), (34690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum071 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum072 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum073 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum071 (mem173 Elkies28.K28Q043.datum071 hm0) ⟨34688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum072 (mem173 Elkies28.K28Q043.datum072 hm1) ⟨34689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum073 (mem173 Elkies28.K28Q043.datum073 hm2) ⟨34690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139434

namespace Row139435
local instance : Fact (Nat.Prime 411937) := ⟨Elkies28.K28Q043.datum075.prime⟩
noncomputable def split : SplitData 411937 where
  t0 := Elkies28.K28Q043.datum075.translatedRoot
  t1 := Elkies28.K28Q043.datum076.translatedRoot
  t2 := Elkies28.K28Q043.datum077.translatedRoot
  exponent := Elkies28.K28Q043.datum075.exponent
  root0 := Elkies28.K28Q043.datum075.root
  root1 := Elkies28.K28Q043.datum076.root
  root2 := Elkies28.K28Q043.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139435)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34692, by decide⟩ ⟨34693, by decide⟩ ⟨34694, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139435) = [(34692, 2), (34693, 2), (34694, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum075 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum076 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum077 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum075 (mem173 Elkies28.K28Q043.datum075 hm0) ⟨34692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum076 (mem173 Elkies28.K28Q043.datum076 hm1) ⟨34693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum077 (mem173 Elkies28.K28Q043.datum077 hm2) ⟨34694, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139435

namespace Row139436
local instance : Fact (Nat.Prime 412193) := ⟨Elkies28.K28Q043.datum092.prime⟩
noncomputable def split : SplitData 412193 where
  t0 := Elkies28.K28Q043.datum092.translatedRoot
  t1 := Elkies28.K28Q043.datum093.translatedRoot
  t2 := Elkies28.K28Q043.datum094.translatedRoot
  exponent := Elkies28.K28Q043.datum092.exponent
  root0 := Elkies28.K28Q043.datum092.root
  root1 := Elkies28.K28Q043.datum093.root
  root2 := Elkies28.K28Q043.datum094.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139436)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34709, by decide⟩ ⟨34710, by decide⟩ ⟨34711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139436) = [(34709, 2), (34710, 2), (34711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum092 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum093 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum094 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum092 (mem173 Elkies28.K28Q043.datum092 hm0) ⟨34709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum093 (mem173 Elkies28.K28Q043.datum093 hm1) ⟨34710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum094 (mem173 Elkies28.K28Q043.datum094 hm2) ⟨34711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139436

namespace Row139437
local instance : Fact (Nat.Prime 412201) := ⟨Elkies28.K28Q043.datum095.prime⟩
noncomputable def split : SplitData 412201 where
  t0 := Elkies28.K28Q043.datum095.translatedRoot
  t1 := Elkies28.K28Q043.datum096.translatedRoot
  t2 := Elkies28.K28Q043.datum097.translatedRoot
  exponent := Elkies28.K28Q043.datum095.exponent
  root0 := Elkies28.K28Q043.datum095.root
  root1 := Elkies28.K28Q043.datum096.root
  root2 := Elkies28.K28Q043.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139437)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34712, by decide⟩ ⟨34713, by decide⟩ ⟨34714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139437) = [(34712, 2), (34713, 2), (34714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum095 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum096 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum097 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum095 (mem173 Elkies28.K28Q043.datum095 hm0) ⟨34712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum096 (mem173 Elkies28.K28Q043.datum096 hm1) ⟨34713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum097 (mem173 Elkies28.K28Q043.datum097 hm2) ⟨34714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139437

namespace Row139438
local instance : Fact (Nat.Prime 412303) := ⟨Elkies28.K28Q043.datum103.prime⟩
noncomputable def split : SplitData 412303 where
  t0 := Elkies28.K28Q043.datum103.translatedRoot
  t1 := Elkies28.K28Q043.datum104.translatedRoot
  t2 := Elkies28.K28Q043.datum105.translatedRoot
  exponent := Elkies28.K28Q043.datum103.exponent
  root0 := Elkies28.K28Q043.datum103.root
  root1 := Elkies28.K28Q043.datum104.root
  root2 := Elkies28.K28Q043.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139438)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34720, by decide⟩ ⟨34721, by decide⟩ ⟨34722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139438) = [(34720, 2), (34721, 2), (34722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum103 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum104 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum105 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum103 (mem173 Elkies28.K28Q043.datum103 hm0) ⟨34720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum104 (mem173 Elkies28.K28Q043.datum104 hm1) ⟨34721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum105 (mem173 Elkies28.K28Q043.datum105 hm2) ⟨34722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139438

namespace Row139439
local instance : Fact (Nat.Prime 412339) := ⟨Elkies28.K28Q043.datum107.prime⟩
noncomputable def split : SplitData 412339 where
  t0 := Elkies28.K28Q043.datum107.translatedRoot
  t1 := Elkies28.K28Q043.datum108.translatedRoot
  t2 := Elkies28.K28Q043.datum109.translatedRoot
  exponent := Elkies28.K28Q043.datum107.exponent
  root0 := Elkies28.K28Q043.datum107.root
  root1 := Elkies28.K28Q043.datum108.root
  root2 := Elkies28.K28Q043.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139439)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34724, by decide⟩ ⟨34725, by decide⟩ ⟨34726, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139439) = [(34724, 2), (34725, 2), (34726, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum107 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum108 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum109 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum107 (mem173 Elkies28.K28Q043.datum107 hm0) ⟨34724, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum108 (mem173 Elkies28.K28Q043.datum108 hm1) ⟨34725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum109 (mem173 Elkies28.K28Q043.datum109 hm2) ⟨34726, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139439

namespace Row139440
local instance : Fact (Nat.Prime 412343) := ⟨Elkies28.K28Q043.datum110.prime⟩
noncomputable def split : SplitData 412343 where
  t0 := Elkies28.K28Q043.datum110.translatedRoot
  t1 := Elkies28.K28Q043.datum111.translatedRoot
  t2 := Elkies28.K28Q043.datum112.translatedRoot
  exponent := Elkies28.K28Q043.datum110.exponent
  root0 := Elkies28.K28Q043.datum110.root
  root1 := Elkies28.K28Q043.datum111.root
  root2 := Elkies28.K28Q043.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139440)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34727, by decide⟩ ⟨34728, by decide⟩ ⟨34729, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139440) = [(34727, 2), (34728, 2), (34729, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum110 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum111 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum112 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum110 (mem173 Elkies28.K28Q043.datum110 hm0) ⟨34727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum111 (mem173 Elkies28.K28Q043.datum111 hm1) ⟨34728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum112 (mem173 Elkies28.K28Q043.datum112 hm2) ⟨34729, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139440

namespace Row139441
local instance : Fact (Nat.Prime 412457) := ⟨Elkies28.K28Q043.datum114.prime⟩
noncomputable def split : SplitData 412457 where
  t0 := Elkies28.K28Q043.datum114.translatedRoot
  t1 := Elkies28.K28Q043.datum115.translatedRoot
  t2 := Elkies28.K28Q043.datum116.translatedRoot
  exponent := Elkies28.K28Q043.datum114.exponent
  root0 := Elkies28.K28Q043.datum114.root
  root1 := Elkies28.K28Q043.datum115.root
  root2 := Elkies28.K28Q043.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139441)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34731, by decide⟩ ⟨34732, by decide⟩ ⟨34733, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139441) = [(34731, 2), (34732, 2), (34733, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum114 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum115 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum116 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum114 (mem173 Elkies28.K28Q043.datum114 hm0) ⟨34731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum115 (mem173 Elkies28.K28Q043.datum115 hm1) ⟨34732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum116 (mem173 Elkies28.K28Q043.datum116 hm2) ⟨34733, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139441

namespace Row139442
local instance : Fact (Nat.Prime 412487) := ⟨Elkies28.K28Q043.datum118.prime⟩
noncomputable def split : SplitData 412487 where
  t0 := Elkies28.K28Q043.datum118.translatedRoot
  t1 := Elkies28.K28Q043.datum119.translatedRoot
  t2 := Elkies28.K28Q043.datum120.translatedRoot
  exponent := Elkies28.K28Q043.datum118.exponent
  root0 := Elkies28.K28Q043.datum118.root
  root1 := Elkies28.K28Q043.datum119.root
  root2 := Elkies28.K28Q043.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139442)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34735, by decide⟩ ⟨34736, by decide⟩ ⟨34737, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139442) = [(34735, 2), (34736, 2), (34737, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum118 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum119 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum120 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum118 (mem173 Elkies28.K28Q043.datum118 hm0) ⟨34735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum119 (mem173 Elkies28.K28Q043.datum119 hm1) ⟨34736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum120 (mem173 Elkies28.K28Q043.datum120 hm2) ⟨34737, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139442

namespace Row139443
local instance : Fact (Nat.Prime 412603) := ⟨Elkies28.K28Q043.datum128.prime⟩
noncomputable def split : SplitData 412603 where
  t0 := Elkies28.K28Q043.datum128.translatedRoot
  t1 := Elkies28.K28Q043.datum129.translatedRoot
  t2 := Elkies28.K28Q043.datum130.translatedRoot
  exponent := Elkies28.K28Q043.datum128.exponent
  root0 := Elkies28.K28Q043.datum128.root
  root1 := Elkies28.K28Q043.datum129.root
  root2 := Elkies28.K28Q043.datum130.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139443)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34745, by decide⟩ ⟨34746, by decide⟩ ⟨34747, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139443) = [(34745, 2), (34746, 2), (34747, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum128 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum129 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum130 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum128 (mem173 Elkies28.K28Q043.datum128 hm0) ⟨34745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum129 (mem173 Elkies28.K28Q043.datum129 hm1) ⟨34746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum130 (mem173 Elkies28.K28Q043.datum130 hm2) ⟨34747, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139443

namespace Row139444
local instance : Fact (Nat.Prime 412639) := ⟨Elkies28.K28Q043.datum133.prime⟩
noncomputable def split : SplitData 412639 where
  t0 := Elkies28.K28Q043.datum133.translatedRoot
  t1 := Elkies28.K28Q043.datum134.translatedRoot
  t2 := Elkies28.K28Q043.datum135.translatedRoot
  exponent := Elkies28.K28Q043.datum133.exponent
  root0 := Elkies28.K28Q043.datum133.root
  root1 := Elkies28.K28Q043.datum134.root
  root2 := Elkies28.K28Q043.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139444)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34750, by decide⟩ ⟨34751, by decide⟩ ⟨34752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139444) = [(34750, 2), (34751, 2), (34752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum133 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum134 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum135 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum133 (mem173 Elkies28.K28Q043.datum133 hm0) ⟨34750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum134 (mem173 Elkies28.K28Q043.datum134 hm1) ⟨34751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum135 (mem173 Elkies28.K28Q043.datum135 hm2) ⟨34752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139444

namespace Row139445
local instance : Fact (Nat.Prime 412667) := ⟨Elkies28.K28Q043.datum138.prime⟩
noncomputable def split : SplitData 412667 where
  t0 := Elkies28.K28Q043.datum138.translatedRoot
  t1 := Elkies28.K28Q043.datum139.translatedRoot
  t2 := Elkies28.K28Q043.datum140.translatedRoot
  exponent := Elkies28.K28Q043.datum138.exponent
  root0 := Elkies28.K28Q043.datum138.root
  root1 := Elkies28.K28Q043.datum139.root
  root2 := Elkies28.K28Q043.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139445)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34755, by decide⟩ ⟨34756, by decide⟩ ⟨34757, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139445) = [(34755, 2), (34756, 2), (34757, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum138 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum139 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum140 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum138 (mem173 Elkies28.K28Q043.datum138 hm0) ⟨34755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum139 (mem173 Elkies28.K28Q043.datum139 hm1) ⟨34756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum140 (mem173 Elkies28.K28Q043.datum140 hm2) ⟨34757, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139445

namespace Row139446
local instance : Fact (Nat.Prime 412943) := ⟨Elkies28.K28Q043.datum149.prime⟩
noncomputable def split : SplitData 412943 where
  t0 := Elkies28.K28Q043.datum149.translatedRoot
  t1 := Elkies28.K28Q043.datum150.translatedRoot
  t2 := Elkies28.K28Q043.datum151.translatedRoot
  exponent := Elkies28.K28Q043.datum149.exponent
  root0 := Elkies28.K28Q043.datum149.root
  root1 := Elkies28.K28Q043.datum150.root
  root2 := Elkies28.K28Q043.datum151.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139446)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34766, by decide⟩ ⟨34767, by decide⟩ ⟨34768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139446) = [(34766, 2), (34767, 2), (34768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum149 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum150 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum151 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum149 (mem173 Elkies28.K28Q043.datum149 hm0) ⟨34766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum150 (mem173 Elkies28.K28Q043.datum150 hm1) ⟨34767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum151 (mem173 Elkies28.K28Q043.datum151 hm2) ⟨34768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139446

namespace Row139447
local instance : Fact (Nat.Prime 413053) := ⟨Elkies28.K28Q043.datum155.prime⟩
noncomputable def split : SplitData 413053 where
  t0 := Elkies28.K28Q043.datum155.translatedRoot
  t1 := Elkies28.K28Q043.datum156.translatedRoot
  t2 := Elkies28.K28Q043.datum157.translatedRoot
  exponent := Elkies28.K28Q043.datum155.exponent
  root0 := Elkies28.K28Q043.datum155.root
  root1 := Elkies28.K28Q043.datum156.root
  root2 := Elkies28.K28Q043.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 139447)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨34772, by decide⟩ ⟨34773, by decide⟩ ⟨34774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 139447) = [(34772, 2), (34773, 2), (34774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum155 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum156 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q043.datum157 ∈ Elkies28.K28C173.rawData := by simp [Elkies28.K28C173.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q043.datum155 (mem173 Elkies28.K28Q043.datum155 hm0) ⟨34772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum156 (mem173 Elkies28.K28Q043.datum156 hm1) ⟨34773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q043.datum157 (mem173 Elkies28.K28Q043.datum157 hm2) ⟨34774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row139447

def part000 : List (Fin 149155) := [rowFin 139348, rowFin 139349, rowFin 139350, rowFin 139351, rowFin 139352, rowFin 139353, rowFin 139354, rowFin 139355, rowFin 139356, rowFin 139357]

def part001 : List (Fin 149155) := [rowFin 139358, rowFin 139359, rowFin 139360, rowFin 139361, rowFin 139362, rowFin 139363, rowFin 139364, rowFin 139365, rowFin 139366, rowFin 139367]

def part002 : List (Fin 149155) := [rowFin 139368, rowFin 139369, rowFin 139370, rowFin 139371, rowFin 139372, rowFin 139373, rowFin 139374, rowFin 139375, rowFin 139376, rowFin 139377]

def part003 : List (Fin 149155) := [rowFin 139378, rowFin 139379, rowFin 139380, rowFin 139381, rowFin 139382, rowFin 139383, rowFin 139384, rowFin 139385, rowFin 139386, rowFin 139387]

def part004 : List (Fin 149155) := [rowFin 139388, rowFin 139389, rowFin 139390, rowFin 139391, rowFin 139392, rowFin 139393, rowFin 139394, rowFin 139395, rowFin 139396, rowFin 139397]

def part005 : List (Fin 149155) := [rowFin 139398, rowFin 139399, rowFin 139400, rowFin 139401, rowFin 139402, rowFin 139403, rowFin 139404, rowFin 139405, rowFin 139406, rowFin 139407]

def part006 : List (Fin 149155) := [rowFin 139408, rowFin 139409, rowFin 139410, rowFin 139411, rowFin 139412, rowFin 139413, rowFin 139414, rowFin 139415, rowFin 139416, rowFin 139417]

def part007 : List (Fin 149155) := [rowFin 139418, rowFin 139419, rowFin 139420, rowFin 139421, rowFin 139422, rowFin 139423, rowFin 139424, rowFin 139425, rowFin 139426, rowFin 139427]

def part008 : List (Fin 149155) := [rowFin 139428, rowFin 139429, rowFin 139430, rowFin 139431, rowFin 139432, rowFin 139433, rowFin 139434, rowFin 139435, rowFin 139436, rowFin 139437]

def part009 : List (Fin 149155) := [rowFin 139438, rowFin 139439, rowFin 139440, rowFin 139441, rowFin 139442, rowFin 139443, rowFin 139444, rowFin 139445, rowFin 139446, rowFin 139447]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139348.done (And.intro Row139349.done (And.intro Row139350.done (And.intro Row139351.done (And.intro Row139352.done (And.intro Row139353.done (And.intro Row139354.done (And.intro Row139355.done (And.intro Row139356.done (Row139357.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139358.done (And.intro Row139359.done (And.intro Row139360.done (And.intro Row139361.done (And.intro Row139362.done (And.intro Row139363.done (And.intro Row139364.done (And.intro Row139365.done (And.intro Row139366.done (Row139367.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139368.done (And.intro Row139369.done (And.intro Row139370.done (And.intro Row139371.done (And.intro Row139372.done (And.intro Row139373.done (And.intro Row139374.done (And.intro Row139375.done (And.intro Row139376.done (Row139377.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139378.done (And.intro Row139379.done (And.intro Row139380.done (And.intro Row139381.done (And.intro Row139382.done (And.intro Row139383.done (And.intro Row139384.done (And.intro Row139385.done (And.intro Row139386.done (Row139387.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139388.done (And.intro Row139389.done (And.intro Row139390.done (And.intro Row139391.done (And.intro Row139392.done (And.intro Row139393.done (And.intro Row139394.done (And.intro Row139395.done (And.intro Row139396.done (Row139397.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139398.done (And.intro Row139399.done (And.intro Row139400.done (And.intro Row139401.done (And.intro Row139402.done (And.intro Row139403.done (And.intro Row139404.done (And.intro Row139405.done (And.intro Row139406.done (Row139407.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139408.done (And.intro Row139409.done (And.intro Row139410.done (And.intro Row139411.done (And.intro Row139412.done (And.intro Row139413.done (And.intro Row139414.done (And.intro Row139415.done (And.intro Row139416.done (Row139417.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139418.done (And.intro Row139419.done (And.intro Row139420.done (And.intro Row139421.done (And.intro Row139422.done (And.intro Row139423.done (And.intro Row139424.done (And.intro Row139425.done (And.intro Row139426.done (Row139427.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139428.done (And.intro Row139429.done (And.intro Row139430.done (And.intro Row139431.done (And.intro Row139432.done (And.intro Row139433.done (And.intro Row139434.done (And.intro Row139435.done (And.intro Row139436.done (Row139437.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row139438.done (And.intro Row139439.done (And.intro Row139440.done (And.intro Row139441.done (And.intro Row139442.done (And.intro Row139443.done (And.intro Row139444.done (And.intro Row139445.done (And.intro Row139446.done (Row139447.done)))))))))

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
end Elkies28.ScalarShards.G058
