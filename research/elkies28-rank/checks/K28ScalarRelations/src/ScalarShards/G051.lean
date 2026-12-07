import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q031
import roots.K28Q032
import roots.K28Q033

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G051
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem150 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C150.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem151 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C151.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))))

private lemma mem152 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C152.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))

private lemma mem153 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C153.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N019.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

namespace Row138648
local instance : Fact (Nat.Prime 350971) := ⟨Elkies28.K28Q031.datum194.prime⟩
noncomputable def split : SplitData 350971 where
  t0 := Elkies28.K28Q031.datum194.translatedRoot
  t1 := Elkies28.K28Q031.datum195.translatedRoot
  t2 := Elkies28.K28Q031.datum196.translatedRoot
  exponent := Elkies28.K28Q031.datum194.exponent
  root0 := Elkies28.K28Q031.datum194.root
  root1 := Elkies28.K28Q031.datum195.root
  root2 := Elkies28.K28Q031.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30011, by decide⟩ ⟨30012, by decide⟩ ⟨30013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138648) = [(30011, 2), (30012, 2), (30013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum194 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum195 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum196 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum194 (mem150 Elkies28.K28Q031.datum194 hm0) ⟨30011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum195 (mem150 Elkies28.K28Q031.datum195 hm1) ⟨30012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum196 (mem150 Elkies28.K28Q031.datum196 hm2) ⟨30013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138648

namespace Row138649
local instance : Fact (Nat.Prime 351031) := ⟨Elkies28.K28Q031.datum201.prime⟩
noncomputable def split : SplitData 351031 where
  t0 := Elkies28.K28Q031.datum201.translatedRoot
  t1 := Elkies28.K28Q031.datum202.translatedRoot
  t2 := Elkies28.K28Q031.datum203.translatedRoot
  exponent := Elkies28.K28Q031.datum201.exponent
  root0 := Elkies28.K28Q031.datum201.root
  root1 := Elkies28.K28Q031.datum202.root
  root2 := Elkies28.K28Q031.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30018, by decide⟩ ⟨30019, by decide⟩ ⟨30020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138649) = [(30018, 2), (30019, 2), (30020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum201 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum202 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum203 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum201 (mem150 Elkies28.K28Q031.datum201 hm0) ⟨30018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum202 (mem150 Elkies28.K28Q031.datum202 hm1) ⟨30019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum203 (mem150 Elkies28.K28Q031.datum203 hm2) ⟨30020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138649

namespace Row138650
local instance : Fact (Nat.Prime 351061) := ⟨Elkies28.K28Q031.datum209.prime⟩
noncomputable def split : SplitData 351061 where
  t0 := Elkies28.K28Q031.datum209.translatedRoot
  t1 := Elkies28.K28Q031.datum210.translatedRoot
  t2 := Elkies28.K28Q031.datum211.translatedRoot
  exponent := Elkies28.K28Q031.datum209.exponent
  root0 := Elkies28.K28Q031.datum209.root
  root1 := Elkies28.K28Q031.datum210.root
  root2 := Elkies28.K28Q031.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30026, by decide⟩ ⟨30027, by decide⟩ ⟨30028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138650) = [(30026, 2), (30027, 2), (30028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum209 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum210 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum211 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum209 (mem150 Elkies28.K28Q031.datum209 hm0) ⟨30026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum210 (mem150 Elkies28.K28Q031.datum210 hm1) ⟨30027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum211 (mem150 Elkies28.K28Q031.datum211 hm2) ⟨30028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138650

namespace Row138651
local instance : Fact (Nat.Prime 351121) := ⟨Elkies28.K28Q031.datum212.prime⟩
noncomputable def split : SplitData 351121 where
  t0 := Elkies28.K28Q031.datum212.translatedRoot
  t1 := Elkies28.K28Q031.datum213.translatedRoot
  t2 := Elkies28.K28Q031.datum214.translatedRoot
  exponent := Elkies28.K28Q031.datum212.exponent
  root0 := Elkies28.K28Q031.datum212.root
  root1 := Elkies28.K28Q031.datum213.root
  root2 := Elkies28.K28Q031.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30029, by decide⟩ ⟨30030, by decide⟩ ⟨30031, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138651) = [(30029, 2), (30030, 2), (30031, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum212 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum213 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum214 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum212 (mem150 Elkies28.K28Q031.datum212 hm0) ⟨30029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum213 (mem150 Elkies28.K28Q031.datum213 hm1) ⟨30030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum214 (mem150 Elkies28.K28Q031.datum214 hm2) ⟨30031, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138651

namespace Row138652
local instance : Fact (Nat.Prime 351157) := ⟨Elkies28.K28Q031.datum215.prime⟩
noncomputable def split : SplitData 351157 where
  t0 := Elkies28.K28Q031.datum215.translatedRoot
  t1 := Elkies28.K28Q031.datum216.translatedRoot
  t2 := Elkies28.K28Q031.datum217.translatedRoot
  exponent := Elkies28.K28Q031.datum215.exponent
  root0 := Elkies28.K28Q031.datum215.root
  root1 := Elkies28.K28Q031.datum216.root
  root2 := Elkies28.K28Q031.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30032, by decide⟩ ⟨30033, by decide⟩ ⟨30034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138652) = [(30032, 2), (30033, 2), (30034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum215 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum216 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum217 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum215 (mem150 Elkies28.K28Q031.datum215 hm0) ⟨30032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum216 (mem150 Elkies28.K28Q031.datum216 hm1) ⟨30033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum217 (mem150 Elkies28.K28Q031.datum217 hm2) ⟨30034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138652

namespace Row138653
local instance : Fact (Nat.Prime 351223) := ⟨Elkies28.K28Q031.datum218.prime⟩
noncomputable def split : SplitData 351223 where
  t0 := Elkies28.K28Q031.datum218.translatedRoot
  t1 := Elkies28.K28Q031.datum219.translatedRoot
  t2 := Elkies28.K28Q031.datum220.translatedRoot
  exponent := Elkies28.K28Q031.datum218.exponent
  root0 := Elkies28.K28Q031.datum218.root
  root1 := Elkies28.K28Q031.datum219.root
  root2 := Elkies28.K28Q031.datum220.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30035, by decide⟩ ⟨30036, by decide⟩ ⟨30037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138653) = [(30035, 2), (30036, 2), (30037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum218 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum219 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum220 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum218 (mem150 Elkies28.K28Q031.datum218 hm0) ⟨30035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum219 (mem150 Elkies28.K28Q031.datum219 hm1) ⟨30036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum220 (mem150 Elkies28.K28Q031.datum220 hm2) ⟨30037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138653

namespace Row138654
local instance : Fact (Nat.Prime 351289) := ⟨Elkies28.K28Q031.datum225.prime⟩
noncomputable def split : SplitData 351289 where
  t0 := Elkies28.K28Q031.datum225.translatedRoot
  t1 := Elkies28.K28Q031.datum226.translatedRoot
  t2 := Elkies28.K28Q031.datum227.translatedRoot
  exponent := Elkies28.K28Q031.datum225.exponent
  root0 := Elkies28.K28Q031.datum225.root
  root1 := Elkies28.K28Q031.datum226.root
  root2 := Elkies28.K28Q031.datum227.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30042, by decide⟩ ⟨30043, by decide⟩ ⟨30044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138654) = [(30042, 2), (30043, 2), (30044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum225 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum226 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum227 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum225 (mem150 Elkies28.K28Q031.datum225 hm0) ⟨30042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum226 (mem150 Elkies28.K28Q031.datum226 hm1) ⟨30043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum227 (mem150 Elkies28.K28Q031.datum227 hm2) ⟨30044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138654

namespace Row138655
local instance : Fact (Nat.Prime 351293) := ⟨Elkies28.K28Q031.datum228.prime⟩
noncomputable def split : SplitData 351293 where
  t0 := Elkies28.K28Q031.datum228.translatedRoot
  t1 := Elkies28.K28Q031.datum229.translatedRoot
  t2 := Elkies28.K28Q031.datum230.translatedRoot
  exponent := Elkies28.K28Q031.datum228.exponent
  root0 := Elkies28.K28Q031.datum228.root
  root1 := Elkies28.K28Q031.datum229.root
  root2 := Elkies28.K28Q031.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30045, by decide⟩ ⟨30046, by decide⟩ ⟨30047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138655) = [(30045, 2), (30046, 2), (30047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum228 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum229 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum230 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum228 (mem150 Elkies28.K28Q031.datum228 hm0) ⟨30045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum229 (mem150 Elkies28.K28Q031.datum229 hm1) ⟨30046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum230 (mem150 Elkies28.K28Q031.datum230 hm2) ⟨30047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138655

namespace Row138656
local instance : Fact (Nat.Prime 351341) := ⟨Elkies28.K28Q031.datum232.prime⟩
noncomputable def split : SplitData 351341 where
  t0 := Elkies28.K28Q031.datum232.translatedRoot
  t1 := Elkies28.K28Q031.datum233.translatedRoot
  t2 := Elkies28.K28Q031.datum234.translatedRoot
  exponent := Elkies28.K28Q031.datum232.exponent
  root0 := Elkies28.K28Q031.datum232.root
  root1 := Elkies28.K28Q031.datum233.root
  root2 := Elkies28.K28Q031.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30049, by decide⟩ ⟨30050, by decide⟩ ⟨30051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138656) = [(30049, 2), (30050, 2), (30051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum232 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum233 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum234 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum232 (mem150 Elkies28.K28Q031.datum232 hm0) ⟨30049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum233 (mem150 Elkies28.K28Q031.datum233 hm1) ⟨30050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum234 (mem150 Elkies28.K28Q031.datum234 hm2) ⟨30051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138656

namespace Row138657
local instance : Fact (Nat.Prime 351457) := ⟨Elkies28.K28Q031.datum242.prime⟩
noncomputable def split : SplitData 351457 where
  t0 := Elkies28.K28Q031.datum242.translatedRoot
  t1 := Elkies28.K28Q031.datum243.translatedRoot
  t2 := Elkies28.K28Q031.datum244.translatedRoot
  exponent := Elkies28.K28Q031.datum242.exponent
  root0 := Elkies28.K28Q031.datum242.root
  root1 := Elkies28.K28Q031.datum243.root
  root2 := Elkies28.K28Q031.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30059, by decide⟩ ⟨30060, by decide⟩ ⟨30061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138657) = [(30059, 2), (30060, 2), (30061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum242 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum243 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum244 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum242 (mem150 Elkies28.K28Q031.datum242 hm0) ⟨30059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum243 (mem150 Elkies28.K28Q031.datum243 hm1) ⟨30060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum244 (mem150 Elkies28.K28Q031.datum244 hm2) ⟨30061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138657

namespace Row138658
local instance : Fact (Nat.Prime 351469) := ⟨Elkies28.K28Q031.datum245.prime⟩
noncomputable def split : SplitData 351469 where
  t0 := Elkies28.K28Q031.datum245.translatedRoot
  t1 := Elkies28.K28Q031.datum246.translatedRoot
  t2 := Elkies28.K28Q031.datum247.translatedRoot
  exponent := Elkies28.K28Q031.datum245.exponent
  root0 := Elkies28.K28Q031.datum245.root
  root1 := Elkies28.K28Q031.datum246.root
  root2 := Elkies28.K28Q031.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30062, by decide⟩ ⟨30063, by decide⟩ ⟨30064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138658) = [(30062, 2), (30063, 2), (30064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum245 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum246 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum247 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum245 (mem150 Elkies28.K28Q031.datum245 hm0) ⟨30062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum246 (mem150 Elkies28.K28Q031.datum246 hm1) ⟨30063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum247 (mem150 Elkies28.K28Q031.datum247 hm2) ⟨30064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138658

namespace Row138659
local instance : Fact (Nat.Prime 351517) := ⟨Elkies28.K28Q031.datum250.prime⟩
noncomputable def split : SplitData 351517 where
  t0 := Elkies28.K28Q031.datum250.translatedRoot
  t1 := Elkies28.K28Q031.datum251.translatedRoot
  t2 := Elkies28.K28Q031.datum252.translatedRoot
  exponent := Elkies28.K28Q031.datum250.exponent
  root0 := Elkies28.K28Q031.datum250.root
  root1 := Elkies28.K28Q031.datum251.root
  root2 := Elkies28.K28Q031.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30067, by decide⟩ ⟨30068, by decide⟩ ⟨30069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138659) = [(30067, 2), (30068, 2), (30069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum250 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum251 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum252 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum250 (mem150 Elkies28.K28Q031.datum250 hm0) ⟨30067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum251 (mem150 Elkies28.K28Q031.datum251 hm1) ⟨30068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum252 (mem150 Elkies28.K28Q031.datum252 hm2) ⟨30069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138659

namespace Row138660
local instance : Fact (Nat.Prime 351529) := ⟨Elkies28.K28Q031.datum253.prime⟩
noncomputable def split : SplitData 351529 where
  t0 := Elkies28.K28Q031.datum253.translatedRoot
  t1 := Elkies28.K28Q031.datum254.translatedRoot
  t2 := Elkies28.K28Q031.datum255.translatedRoot
  exponent := Elkies28.K28Q031.datum253.exponent
  root0 := Elkies28.K28Q031.datum253.root
  root1 := Elkies28.K28Q031.datum254.root
  root2 := Elkies28.K28Q031.datum255.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30070, by decide⟩ ⟨30071, by decide⟩ ⟨30072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138660) = [(30070, 2), (30071, 2), (30072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum253 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum254 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum255 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum253 (mem150 Elkies28.K28Q031.datum253 hm0) ⟨30070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum254 (mem150 Elkies28.K28Q031.datum254 hm1) ⟨30071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum255 (mem150 Elkies28.K28Q031.datum255 hm2) ⟨30072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138660

namespace Row138661
local instance : Fact (Nat.Prime 351653) := ⟨Elkies28.K28Q031.datum259.prime⟩
noncomputable def split : SplitData 351653 where
  t0 := Elkies28.K28Q031.datum259.translatedRoot
  t1 := Elkies28.K28Q031.datum260.translatedRoot
  t2 := Elkies28.K28Q031.datum261.translatedRoot
  exponent := Elkies28.K28Q031.datum259.exponent
  root0 := Elkies28.K28Q031.datum259.root
  root1 := Elkies28.K28Q031.datum260.root
  root2 := Elkies28.K28Q031.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30076, by decide⟩ ⟨30077, by decide⟩ ⟨30078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138661) = [(30076, 2), (30077, 2), (30078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum259 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum260 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum261 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum259 (mem150 Elkies28.K28Q031.datum259 hm0) ⟨30076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum260 (mem150 Elkies28.K28Q031.datum260 hm1) ⟨30077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum261 (mem150 Elkies28.K28Q031.datum261 hm2) ⟨30078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138661

namespace Row138662
local instance : Fact (Nat.Prime 351751) := ⟨Elkies28.K28Q031.datum267.prime⟩
noncomputable def split : SplitData 351751 where
  t0 := Elkies28.K28Q031.datum267.translatedRoot
  t1 := Elkies28.K28Q031.datum268.translatedRoot
  t2 := Elkies28.K28Q031.datum269.translatedRoot
  exponent := Elkies28.K28Q031.datum267.exponent
  root0 := Elkies28.K28Q031.datum267.root
  root1 := Elkies28.K28Q031.datum268.root
  root2 := Elkies28.K28Q031.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30084, by decide⟩ ⟨30085, by decide⟩ ⟨30086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138662) = [(30084, 2), (30085, 2), (30086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum267 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum268 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum269 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum267 (mem150 Elkies28.K28Q031.datum267 hm0) ⟨30084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum268 (mem150 Elkies28.K28Q031.datum268 hm1) ⟨30085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum269 (mem150 Elkies28.K28Q031.datum269 hm2) ⟨30086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138662

namespace Row138663
local instance : Fact (Nat.Prime 351797) := ⟨Elkies28.K28Q031.datum272.prime⟩
noncomputable def split : SplitData 351797 where
  t0 := Elkies28.K28Q031.datum272.translatedRoot
  t1 := Elkies28.K28Q031.datum273.translatedRoot
  t2 := Elkies28.K28Q031.datum274.translatedRoot
  exponent := Elkies28.K28Q031.datum272.exponent
  root0 := Elkies28.K28Q031.datum272.root
  root1 := Elkies28.K28Q031.datum273.root
  root2 := Elkies28.K28Q031.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30089, by decide⟩ ⟨30090, by decide⟩ ⟨30091, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138663) = [(30089, 2), (30090, 2), (30091, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum272 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum273 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum274 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum272 (mem150 Elkies28.K28Q031.datum272 hm0) ⟨30089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum273 (mem150 Elkies28.K28Q031.datum273 hm1) ⟨30090, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum274 (mem150 Elkies28.K28Q031.datum274 hm2) ⟨30091, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138663

namespace Row138664
local instance : Fact (Nat.Prime 351847) := ⟨Elkies28.K28Q031.datum276.prime⟩
noncomputable def split : SplitData 351847 where
  t0 := Elkies28.K28Q031.datum276.translatedRoot
  t1 := Elkies28.K28Q031.datum277.translatedRoot
  t2 := Elkies28.K28Q031.datum278.translatedRoot
  exponent := Elkies28.K28Q031.datum276.exponent
  root0 := Elkies28.K28Q031.datum276.root
  root1 := Elkies28.K28Q031.datum277.root
  root2 := Elkies28.K28Q031.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30093, by decide⟩ ⟨30094, by decide⟩ ⟨30095, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138664) = [(30093, 2), (30094, 2), (30095, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum276 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum277 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum278 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum276 (mem150 Elkies28.K28Q031.datum276 hm0) ⟨30093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum277 (mem150 Elkies28.K28Q031.datum277 hm1) ⟨30094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum278 (mem150 Elkies28.K28Q031.datum278 hm2) ⟨30095, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138664

namespace Row138665
local instance : Fact (Nat.Prime 351971) := ⟨Elkies28.K28Q031.datum286.prime⟩
noncomputable def split : SplitData 351971 where
  t0 := Elkies28.K28Q031.datum286.translatedRoot
  t1 := Elkies28.K28Q031.datum287.translatedRoot
  t2 := Elkies28.K28Q031.datum288.translatedRoot
  exponent := Elkies28.K28Q031.datum286.exponent
  root0 := Elkies28.K28Q031.datum286.root
  root1 := Elkies28.K28Q031.datum287.root
  root2 := Elkies28.K28Q031.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30103, by decide⟩ ⟨30104, by decide⟩ ⟨30105, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138665) = [(30103, 2), (30104, 2), (30105, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum286 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum287 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum288 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum286 (mem150 Elkies28.K28Q031.datum286 hm0) ⟨30103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum287 (mem150 Elkies28.K28Q031.datum287 hm1) ⟨30104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum288 (mem150 Elkies28.K28Q031.datum288 hm2) ⟨30105, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138665

namespace Row138666
local instance : Fact (Nat.Prime 352249) := ⟨Elkies28.K28Q031.datum305.prime⟩
noncomputable def split : SplitData 352249 where
  t0 := Elkies28.K28Q031.datum305.translatedRoot
  t1 := Elkies28.K28Q031.datum306.translatedRoot
  t2 := Elkies28.K28Q031.datum307.translatedRoot
  exponent := Elkies28.K28Q031.datum305.exponent
  root0 := Elkies28.K28Q031.datum305.root
  root1 := Elkies28.K28Q031.datum306.root
  root2 := Elkies28.K28Q031.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30122, by decide⟩ ⟨30123, by decide⟩ ⟨30124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138666) = [(30122, 2), (30123, 2), (30124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum305 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum306 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum307 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum305 (mem150 Elkies28.K28Q031.datum305 hm0) ⟨30122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum306 (mem150 Elkies28.K28Q031.datum306 hm1) ⟨30123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum307 (mem150 Elkies28.K28Q031.datum307 hm2) ⟨30124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138666

namespace Row138667
local instance : Fact (Nat.Prime 352357) := ⟨Elkies28.K28Q031.datum312.prime⟩
noncomputable def split : SplitData 352357 where
  t0 := Elkies28.K28Q031.datum312.translatedRoot
  t1 := Elkies28.K28Q031.datum313.translatedRoot
  t2 := Elkies28.K28Q031.datum314.translatedRoot
  exponent := Elkies28.K28Q031.datum312.exponent
  root0 := Elkies28.K28Q031.datum312.root
  root1 := Elkies28.K28Q031.datum313.root
  root2 := Elkies28.K28Q031.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30129, by decide⟩ ⟨30130, by decide⟩ ⟨30131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138667) = [(30129, 2), (30130, 2), (30131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum312 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum313 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum314 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum312 (mem150 Elkies28.K28Q031.datum312 hm0) ⟨30129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum313 (mem150 Elkies28.K28Q031.datum313 hm1) ⟨30130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum314 (mem150 Elkies28.K28Q031.datum314 hm2) ⟨30131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138667

namespace Row138668
local instance : Fact (Nat.Prime 352411) := ⟨Elkies28.K28Q031.datum318.prime⟩
noncomputable def split : SplitData 352411 where
  t0 := Elkies28.K28Q031.datum318.translatedRoot
  t1 := Elkies28.K28Q031.datum319.translatedRoot
  t2 := Elkies28.K28Q031.datum320.translatedRoot
  exponent := Elkies28.K28Q031.datum318.exponent
  root0 := Elkies28.K28Q031.datum318.root
  root1 := Elkies28.K28Q031.datum319.root
  root2 := Elkies28.K28Q031.datum320.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30135, by decide⟩ ⟨30136, by decide⟩ ⟨30137, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138668) = [(30135, 2), (30136, 2), (30137, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum318 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum319 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum320 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum318 (mem150 Elkies28.K28Q031.datum318 hm0) ⟨30135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum319 (mem150 Elkies28.K28Q031.datum319 hm1) ⟨30136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum320 (mem150 Elkies28.K28Q031.datum320 hm2) ⟨30137, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138668

namespace Row138669
local instance : Fact (Nat.Prime 352421) := ⟨Elkies28.K28Q031.datum321.prime⟩
noncomputable def split : SplitData 352421 where
  t0 := Elkies28.K28Q031.datum321.translatedRoot
  t1 := Elkies28.K28Q031.datum322.translatedRoot
  t2 := Elkies28.K28Q031.datum323.translatedRoot
  exponent := Elkies28.K28Q031.datum321.exponent
  root0 := Elkies28.K28Q031.datum321.root
  root1 := Elkies28.K28Q031.datum322.root
  root2 := Elkies28.K28Q031.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30138, by decide⟩ ⟨30139, by decide⟩ ⟨30140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138669) = [(30138, 2), (30139, 2), (30140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum321 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum322 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum323 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum321 (mem150 Elkies28.K28Q031.datum321 hm0) ⟨30138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum322 (mem150 Elkies28.K28Q031.datum322 hm1) ⟨30139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum323 (mem150 Elkies28.K28Q031.datum323 hm2) ⟨30140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138669

namespace Row138670
local instance : Fact (Nat.Prime 352633) := ⟨Elkies28.K28Q031.datum334.prime⟩
noncomputable def split : SplitData 352633 where
  t0 := Elkies28.K28Q031.datum334.translatedRoot
  t1 := Elkies28.K28Q031.datum335.translatedRoot
  t2 := Elkies28.K28Q031.datum336.translatedRoot
  exponent := Elkies28.K28Q031.datum334.exponent
  root0 := Elkies28.K28Q031.datum334.root
  root1 := Elkies28.K28Q031.datum335.root
  root2 := Elkies28.K28Q031.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30151, by decide⟩ ⟨30152, by decide⟩ ⟨30153, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138670) = [(30151, 2), (30152, 2), (30153, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum334 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum335 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum336 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum334 (mem150 Elkies28.K28Q031.datum334 hm0) ⟨30151, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum335 (mem150 Elkies28.K28Q031.datum335 hm1) ⟨30152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum336 (mem150 Elkies28.K28Q031.datum336 hm2) ⟨30153, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138670

namespace Row138671
local instance : Fact (Nat.Prime 352739) := ⟨Elkies28.K28Q031.datum340.prime⟩
noncomputable def split : SplitData 352739 where
  t0 := Elkies28.K28Q031.datum340.translatedRoot
  t1 := Elkies28.K28Q031.datum341.translatedRoot
  t2 := Elkies28.K28Q031.datum342.translatedRoot
  exponent := Elkies28.K28Q031.datum340.exponent
  root0 := Elkies28.K28Q031.datum340.root
  root1 := Elkies28.K28Q031.datum341.root
  root2 := Elkies28.K28Q031.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30157, by decide⟩ ⟨30158, by decide⟩ ⟨30159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138671) = [(30157, 2), (30158, 2), (30159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum340 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum341 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum342 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum340 (mem150 Elkies28.K28Q031.datum340 hm0) ⟨30157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum341 (mem150 Elkies28.K28Q031.datum341 hm1) ⟨30158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum342 (mem150 Elkies28.K28Q031.datum342 hm2) ⟨30159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138671

namespace Row138672
local instance : Fact (Nat.Prime 352837) := ⟨Elkies28.K28Q031.datum348.prime⟩
noncomputable def split : SplitData 352837 where
  t0 := Elkies28.K28Q031.datum348.translatedRoot
  t1 := Elkies28.K28Q031.datum349.translatedRoot
  t2 := Elkies28.K28Q031.datum350.translatedRoot
  exponent := Elkies28.K28Q031.datum348.exponent
  root0 := Elkies28.K28Q031.datum348.root
  root1 := Elkies28.K28Q031.datum349.root
  root2 := Elkies28.K28Q031.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30165, by decide⟩ ⟨30166, by decide⟩ ⟨30167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138672) = [(30165, 2), (30166, 2), (30167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum348 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum349 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum350 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum348 (mem150 Elkies28.K28Q031.datum348 hm0) ⟨30165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum349 (mem150 Elkies28.K28Q031.datum349 hm1) ⟨30166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum350 (mem150 Elkies28.K28Q031.datum350 hm2) ⟨30167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138672

namespace Row138673
local instance : Fact (Nat.Prime 352883) := ⟨Elkies28.K28Q031.datum353.prime⟩
noncomputable def split : SplitData 352883 where
  t0 := Elkies28.K28Q031.datum353.translatedRoot
  t1 := Elkies28.K28Q031.datum354.translatedRoot
  t2 := Elkies28.K28Q031.datum355.translatedRoot
  exponent := Elkies28.K28Q031.datum353.exponent
  root0 := Elkies28.K28Q031.datum353.root
  root1 := Elkies28.K28Q031.datum354.root
  root2 := Elkies28.K28Q031.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30170, by decide⟩ ⟨30171, by decide⟩ ⟨30172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138673) = [(30170, 2), (30171, 2), (30172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum353 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum354 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum355 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum353 (mem150 Elkies28.K28Q031.datum353 hm0) ⟨30170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum354 (mem150 Elkies28.K28Q031.datum354 hm1) ⟨30171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum355 (mem150 Elkies28.K28Q031.datum355 hm2) ⟨30172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138673

namespace Row138674
local instance : Fact (Nat.Prime 352939) := ⟨Elkies28.K28Q031.datum358.prime⟩
noncomputable def split : SplitData 352939 where
  t0 := Elkies28.K28Q031.datum358.translatedRoot
  t1 := Elkies28.K28Q031.datum359.translatedRoot
  t2 := Elkies28.K28Q031.datum360.translatedRoot
  exponent := Elkies28.K28Q031.datum358.exponent
  root0 := Elkies28.K28Q031.datum358.root
  root1 := Elkies28.K28Q031.datum359.root
  root2 := Elkies28.K28Q031.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30175, by decide⟩ ⟨30176, by decide⟩ ⟨30177, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138674) = [(30175, 2), (30176, 2), (30177, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum358 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum359 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum360 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum358 (mem150 Elkies28.K28Q031.datum358 hm0) ⟨30175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum359 (mem150 Elkies28.K28Q031.datum359 hm1) ⟨30176, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum360 (mem150 Elkies28.K28Q031.datum360 hm2) ⟨30177, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138674

namespace Row138675
local instance : Fact (Nat.Prime 352973) := ⟨Elkies28.K28Q031.datum361.prime⟩
noncomputable def split : SplitData 352973 where
  t0 := Elkies28.K28Q031.datum361.translatedRoot
  t1 := Elkies28.K28Q031.datum362.translatedRoot
  t2 := Elkies28.K28Q031.datum363.translatedRoot
  exponent := Elkies28.K28Q031.datum361.exponent
  root0 := Elkies28.K28Q031.datum361.root
  root1 := Elkies28.K28Q031.datum362.root
  root2 := Elkies28.K28Q031.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30178, by decide⟩ ⟨30179, by decide⟩ ⟨30180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138675) = [(30178, 2), (30179, 2), (30180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum361 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum362 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum363 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum361 (mem150 Elkies28.K28Q031.datum361 hm0) ⟨30178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum362 (mem150 Elkies28.K28Q031.datum362 hm1) ⟨30179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum363 (mem150 Elkies28.K28Q031.datum363 hm2) ⟨30180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138675

namespace Row138676
local instance : Fact (Nat.Prime 353173) := ⟨Elkies28.K28Q031.datum374.prime⟩
noncomputable def split : SplitData 353173 where
  t0 := Elkies28.K28Q031.datum374.translatedRoot
  t1 := Elkies28.K28Q031.datum375.translatedRoot
  t2 := Elkies28.K28Q031.datum376.translatedRoot
  exponent := Elkies28.K28Q031.datum374.exponent
  root0 := Elkies28.K28Q031.datum374.root
  root1 := Elkies28.K28Q031.datum375.root
  root2 := Elkies28.K28Q031.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30191, by decide⟩ ⟨30192, by decide⟩ ⟨30193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138676) = [(30191, 2), (30192, 2), (30193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum374 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum375 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum376 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum374 (mem150 Elkies28.K28Q031.datum374 hm0) ⟨30191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum375 (mem150 Elkies28.K28Q031.datum375 hm1) ⟨30192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum376 (mem150 Elkies28.K28Q031.datum376 hm2) ⟨30193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138676

namespace Row138677
local instance : Fact (Nat.Prime 353333) := ⟨Elkies28.K28Q031.datum382.prime⟩
noncomputable def split : SplitData 353333 where
  t0 := Elkies28.K28Q031.datum382.translatedRoot
  t1 := Elkies28.K28Q031.datum383.translatedRoot
  t2 := Elkies28.K28Q031.datum384.translatedRoot
  exponent := Elkies28.K28Q031.datum382.exponent
  root0 := Elkies28.K28Q031.datum382.root
  root1 := Elkies28.K28Q031.datum383.root
  root2 := Elkies28.K28Q031.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30199, by decide⟩ ⟨30200, by decide⟩ ⟨30201, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138677) = [(30199, 2), (30200, 2), (30201, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum382 ∈ Elkies28.K28C150.rawData := by simp [Elkies28.K28C150.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum383 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum384 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum382 (mem150 Elkies28.K28Q031.datum382 hm0) ⟨30199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum383 (mem151 Elkies28.K28Q031.datum383 hm1) ⟨30200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum384 (mem151 Elkies28.K28Q031.datum384 hm2) ⟨30201, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138677

namespace Row138678
local instance : Fact (Nat.Prime 353459) := ⟨Elkies28.K28Q031.datum391.prime⟩
noncomputable def split : SplitData 353459 where
  t0 := Elkies28.K28Q031.datum391.translatedRoot
  t1 := Elkies28.K28Q031.datum392.translatedRoot
  t2 := Elkies28.K28Q031.datum393.translatedRoot
  exponent := Elkies28.K28Q031.datum391.exponent
  root0 := Elkies28.K28Q031.datum391.root
  root1 := Elkies28.K28Q031.datum392.root
  root2 := Elkies28.K28Q031.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30208, by decide⟩ ⟨30209, by decide⟩ ⟨30210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138678) = [(30208, 2), (30209, 2), (30210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum391 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum392 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q031.datum393 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q031.datum391 (mem151 Elkies28.K28Q031.datum391 hm0) ⟨30208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum392 (mem151 Elkies28.K28Q031.datum392 hm1) ⟨30209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q031.datum393 (mem151 Elkies28.K28Q031.datum393 hm2) ⟨30210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138678

namespace Row138679
local instance : Fact (Nat.Prime 353657) := ⟨Elkies28.K28Q032.datum002.prime⟩
noncomputable def split : SplitData 353657 where
  t0 := Elkies28.K28Q032.datum002.translatedRoot
  t1 := Elkies28.K28Q032.datum003.translatedRoot
  t2 := Elkies28.K28Q032.datum004.translatedRoot
  exponent := Elkies28.K28Q032.datum002.exponent
  root0 := Elkies28.K28Q032.datum002.root
  root1 := Elkies28.K28Q032.datum003.root
  root2 := Elkies28.K28Q032.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30219, by decide⟩ ⟨30220, by decide⟩ ⟨30221, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138679) = [(30219, 2), (30220, 2), (30221, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum002 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum003 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum004 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum002 (mem151 Elkies28.K28Q032.datum002 hm0) ⟨30219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum003 (mem151 Elkies28.K28Q032.datum003 hm1) ⟨30220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum004 (mem151 Elkies28.K28Q032.datum004 hm2) ⟨30221, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138679

namespace Row138680
local instance : Fact (Nat.Prime 353777) := ⟨Elkies28.K28Q032.datum012.prime⟩
noncomputable def split : SplitData 353777 where
  t0 := Elkies28.K28Q032.datum012.translatedRoot
  t1 := Elkies28.K28Q032.datum013.translatedRoot
  t2 := Elkies28.K28Q032.datum014.translatedRoot
  exponent := Elkies28.K28Q032.datum012.exponent
  root0 := Elkies28.K28Q032.datum012.root
  root1 := Elkies28.K28Q032.datum013.root
  root2 := Elkies28.K28Q032.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30229, by decide⟩ ⟨30230, by decide⟩ ⟨30231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138680) = [(30229, 2), (30230, 2), (30231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum012 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum013 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum014 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum012 (mem151 Elkies28.K28Q032.datum012 hm0) ⟨30229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum013 (mem151 Elkies28.K28Q032.datum013 hm1) ⟨30230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum014 (mem151 Elkies28.K28Q032.datum014 hm2) ⟨30231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138680

namespace Row138681
local instance : Fact (Nat.Prime 353891) := ⟨Elkies28.K28Q032.datum020.prime⟩
noncomputable def split : SplitData 353891 where
  t0 := Elkies28.K28Q032.datum020.translatedRoot
  t1 := Elkies28.K28Q032.datum021.translatedRoot
  t2 := Elkies28.K28Q032.datum022.translatedRoot
  exponent := Elkies28.K28Q032.datum020.exponent
  root0 := Elkies28.K28Q032.datum020.root
  root1 := Elkies28.K28Q032.datum021.root
  root2 := Elkies28.K28Q032.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30237, by decide⟩ ⟨30238, by decide⟩ ⟨30239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138681) = [(30237, 2), (30238, 2), (30239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum020 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum021 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum022 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum020 (mem151 Elkies28.K28Q032.datum020 hm0) ⟨30237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum021 (mem151 Elkies28.K28Q032.datum021 hm1) ⟨30238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum022 (mem151 Elkies28.K28Q032.datum022 hm2) ⟨30239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138681

namespace Row138682
local instance : Fact (Nat.Prime 353939) := ⟨Elkies28.K28Q032.datum026.prime⟩
noncomputable def split : SplitData 353939 where
  t0 := Elkies28.K28Q032.datum026.translatedRoot
  t1 := Elkies28.K28Q032.datum027.translatedRoot
  t2 := Elkies28.K28Q032.datum028.translatedRoot
  exponent := Elkies28.K28Q032.datum026.exponent
  root0 := Elkies28.K28Q032.datum026.root
  root1 := Elkies28.K28Q032.datum027.root
  root2 := Elkies28.K28Q032.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30243, by decide⟩ ⟨30244, by decide⟩ ⟨30245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138682) = [(30243, 2), (30244, 2), (30245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum026 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum027 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum028 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum026 (mem151 Elkies28.K28Q032.datum026 hm0) ⟨30243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum027 (mem151 Elkies28.K28Q032.datum027 hm1) ⟨30244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum028 (mem151 Elkies28.K28Q032.datum028 hm2) ⟨30245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138682

namespace Row138683
local instance : Fact (Nat.Prime 353963) := ⟨Elkies28.K28Q032.datum029.prime⟩
noncomputable def split : SplitData 353963 where
  t0 := Elkies28.K28Q032.datum029.translatedRoot
  t1 := Elkies28.K28Q032.datum030.translatedRoot
  t2 := Elkies28.K28Q032.datum031.translatedRoot
  exponent := Elkies28.K28Q032.datum029.exponent
  root0 := Elkies28.K28Q032.datum029.root
  root1 := Elkies28.K28Q032.datum030.root
  root2 := Elkies28.K28Q032.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30246, by decide⟩ ⟨30247, by decide⟩ ⟨30248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138683) = [(30246, 2), (30247, 2), (30248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum029 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum030 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum031 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum029 (mem151 Elkies28.K28Q032.datum029 hm0) ⟨30246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum030 (mem151 Elkies28.K28Q032.datum030 hm1) ⟨30247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum031 (mem151 Elkies28.K28Q032.datum031 hm2) ⟨30248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138683

namespace Row138684
local instance : Fact (Nat.Prime 354041) := ⟨Elkies28.K28Q032.datum035.prime⟩
noncomputable def split : SplitData 354041 where
  t0 := Elkies28.K28Q032.datum035.translatedRoot
  t1 := Elkies28.K28Q032.datum036.translatedRoot
  t2 := Elkies28.K28Q032.datum037.translatedRoot
  exponent := Elkies28.K28Q032.datum035.exponent
  root0 := Elkies28.K28Q032.datum035.root
  root1 := Elkies28.K28Q032.datum036.root
  root2 := Elkies28.K28Q032.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30252, by decide⟩ ⟨30253, by decide⟩ ⟨30254, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138684) = [(30252, 2), (30253, 2), (30254, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum035 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum036 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum037 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum035 (mem151 Elkies28.K28Q032.datum035 hm0) ⟨30252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum036 (mem151 Elkies28.K28Q032.datum036 hm1) ⟨30253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum037 (mem151 Elkies28.K28Q032.datum037 hm2) ⟨30254, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138684

namespace Row138685
local instance : Fact (Nat.Prime 354047) := ⟨Elkies28.K28Q032.datum038.prime⟩
noncomputable def split : SplitData 354047 where
  t0 := Elkies28.K28Q032.datum038.translatedRoot
  t1 := Elkies28.K28Q032.datum039.translatedRoot
  t2 := Elkies28.K28Q032.datum040.translatedRoot
  exponent := Elkies28.K28Q032.datum038.exponent
  root0 := Elkies28.K28Q032.datum038.root
  root1 := Elkies28.K28Q032.datum039.root
  root2 := Elkies28.K28Q032.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30255, by decide⟩ ⟨30256, by decide⟩ ⟨30257, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138685) = [(30255, 2), (30256, 2), (30257, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum038 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum039 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum040 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum038 (mem151 Elkies28.K28Q032.datum038 hm0) ⟨30255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum039 (mem151 Elkies28.K28Q032.datum039 hm1) ⟨30256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum040 (mem151 Elkies28.K28Q032.datum040 hm2) ⟨30257, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138685

namespace Row138686
local instance : Fact (Nat.Prime 354091) := ⟨Elkies28.K28Q032.datum042.prime⟩
noncomputable def split : SplitData 354091 where
  t0 := Elkies28.K28Q032.datum042.translatedRoot
  t1 := Elkies28.K28Q032.datum043.translatedRoot
  t2 := Elkies28.K28Q032.datum044.translatedRoot
  exponent := Elkies28.K28Q032.datum042.exponent
  root0 := Elkies28.K28Q032.datum042.root
  root1 := Elkies28.K28Q032.datum043.root
  root2 := Elkies28.K28Q032.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30259, by decide⟩ ⟨30260, by decide⟩ ⟨30261, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138686) = [(30259, 2), (30260, 2), (30261, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum042 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum043 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum044 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum042 (mem151 Elkies28.K28Q032.datum042 hm0) ⟨30259, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum043 (mem151 Elkies28.K28Q032.datum043 hm1) ⟨30260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum044 (mem151 Elkies28.K28Q032.datum044 hm2) ⟨30261, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138686

namespace Row138687
local instance : Fact (Nat.Prime 354253) := ⟨Elkies28.K28Q032.datum052.prime⟩
noncomputable def split : SplitData 354253 where
  t0 := Elkies28.K28Q032.datum052.translatedRoot
  t1 := Elkies28.K28Q032.datum053.translatedRoot
  t2 := Elkies28.K28Q032.datum054.translatedRoot
  exponent := Elkies28.K28Q032.datum052.exponent
  root0 := Elkies28.K28Q032.datum052.root
  root1 := Elkies28.K28Q032.datum053.root
  root2 := Elkies28.K28Q032.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30269, by decide⟩ ⟨30270, by decide⟩ ⟨30271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138687) = [(30269, 2), (30270, 2), (30271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum052 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum053 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum054 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum052 (mem151 Elkies28.K28Q032.datum052 hm0) ⟨30269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum053 (mem151 Elkies28.K28Q032.datum053 hm1) ⟨30270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum054 (mem151 Elkies28.K28Q032.datum054 hm2) ⟨30271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138687

namespace Row138688
local instance : Fact (Nat.Prime 354377) := ⟨Elkies28.K28Q032.datum064.prime⟩
noncomputable def split : SplitData 354377 where
  t0 := Elkies28.K28Q032.datum064.translatedRoot
  t1 := Elkies28.K28Q032.datum065.translatedRoot
  t2 := Elkies28.K28Q032.datum066.translatedRoot
  exponent := Elkies28.K28Q032.datum064.exponent
  root0 := Elkies28.K28Q032.datum064.root
  root1 := Elkies28.K28Q032.datum065.root
  root2 := Elkies28.K28Q032.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30281, by decide⟩ ⟨30282, by decide⟩ ⟨30283, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138688) = [(30281, 2), (30282, 2), (30283, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum064 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum065 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum066 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum064 (mem151 Elkies28.K28Q032.datum064 hm0) ⟨30281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum065 (mem151 Elkies28.K28Q032.datum065 hm1) ⟨30282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum066 (mem151 Elkies28.K28Q032.datum066 hm2) ⟨30283, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138688

namespace Row138689
local instance : Fact (Nat.Prime 354401) := ⟨Elkies28.K28Q032.datum069.prime⟩
noncomputable def split : SplitData 354401 where
  t0 := Elkies28.K28Q032.datum069.translatedRoot
  t1 := Elkies28.K28Q032.datum070.translatedRoot
  t2 := Elkies28.K28Q032.datum071.translatedRoot
  exponent := Elkies28.K28Q032.datum069.exponent
  root0 := Elkies28.K28Q032.datum069.root
  root1 := Elkies28.K28Q032.datum070.root
  root2 := Elkies28.K28Q032.datum071.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30286, by decide⟩ ⟨30287, by decide⟩ ⟨30288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138689) = [(30286, 2), (30287, 2), (30288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum069 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum070 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum071 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum069 (mem151 Elkies28.K28Q032.datum069 hm0) ⟨30286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum070 (mem151 Elkies28.K28Q032.datum070 hm1) ⟨30287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum071 (mem151 Elkies28.K28Q032.datum071 hm2) ⟨30288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138689

namespace Row138690
local instance : Fact (Nat.Prime 354479) := ⟨Elkies28.K28Q032.datum076.prime⟩
noncomputable def split : SplitData 354479 where
  t0 := Elkies28.K28Q032.datum076.translatedRoot
  t1 := Elkies28.K28Q032.datum077.translatedRoot
  t2 := Elkies28.K28Q032.datum078.translatedRoot
  exponent := Elkies28.K28Q032.datum076.exponent
  root0 := Elkies28.K28Q032.datum076.root
  root1 := Elkies28.K28Q032.datum077.root
  root2 := Elkies28.K28Q032.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30293, by decide⟩ ⟨30294, by decide⟩ ⟨30295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138690) = [(30293, 2), (30294, 2), (30295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum076 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum077 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum078 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum076 (mem151 Elkies28.K28Q032.datum076 hm0) ⟨30293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum077 (mem151 Elkies28.K28Q032.datum077 hm1) ⟨30294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum078 (mem151 Elkies28.K28Q032.datum078 hm2) ⟨30295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138690

namespace Row138691
local instance : Fact (Nat.Prime 354539) := ⟨Elkies28.K28Q032.datum079.prime⟩
noncomputable def split : SplitData 354539 where
  t0 := Elkies28.K28Q032.datum079.translatedRoot
  t1 := Elkies28.K28Q032.datum080.translatedRoot
  t2 := Elkies28.K28Q032.datum081.translatedRoot
  exponent := Elkies28.K28Q032.datum079.exponent
  root0 := Elkies28.K28Q032.datum079.root
  root1 := Elkies28.K28Q032.datum080.root
  root2 := Elkies28.K28Q032.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30296, by decide⟩ ⟨30297, by decide⟩ ⟨30298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138691) = [(30296, 2), (30297, 2), (30298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum079 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum080 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum081 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum079 (mem151 Elkies28.K28Q032.datum079 hm0) ⟨30296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum080 (mem151 Elkies28.K28Q032.datum080 hm1) ⟨30297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum081 (mem151 Elkies28.K28Q032.datum081 hm2) ⟨30298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138691

namespace Row138692
local instance : Fact (Nat.Prime 354587) := ⟨Elkies28.K28Q032.datum083.prime⟩
noncomputable def split : SplitData 354587 where
  t0 := Elkies28.K28Q032.datum083.translatedRoot
  t1 := Elkies28.K28Q032.datum084.translatedRoot
  t2 := Elkies28.K28Q032.datum085.translatedRoot
  exponent := Elkies28.K28Q032.datum083.exponent
  root0 := Elkies28.K28Q032.datum083.root
  root1 := Elkies28.K28Q032.datum084.root
  root2 := Elkies28.K28Q032.datum085.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30300, by decide⟩ ⟨30301, by decide⟩ ⟨30302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138692) = [(30300, 2), (30301, 2), (30302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum083 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum084 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum085 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum083 (mem151 Elkies28.K28Q032.datum083 hm0) ⟨30300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum084 (mem151 Elkies28.K28Q032.datum084 hm1) ⟨30301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum085 (mem151 Elkies28.K28Q032.datum085 hm2) ⟨30302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138692

namespace Row138693
local instance : Fact (Nat.Prime 354727) := ⟨Elkies28.K28Q032.datum089.prime⟩
noncomputable def split : SplitData 354727 where
  t0 := Elkies28.K28Q032.datum089.translatedRoot
  t1 := Elkies28.K28Q032.datum090.translatedRoot
  t2 := Elkies28.K28Q032.datum091.translatedRoot
  exponent := Elkies28.K28Q032.datum089.exponent
  root0 := Elkies28.K28Q032.datum089.root
  root1 := Elkies28.K28Q032.datum090.root
  root2 := Elkies28.K28Q032.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30306, by decide⟩ ⟨30307, by decide⟩ ⟨30308, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138693) = [(30306, 2), (30307, 2), (30308, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum089 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum090 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum091 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum089 (mem151 Elkies28.K28Q032.datum089 hm0) ⟨30306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum090 (mem151 Elkies28.K28Q032.datum090 hm1) ⟨30307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum091 (mem151 Elkies28.K28Q032.datum091 hm2) ⟨30308, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138693

namespace Row138694
local instance : Fact (Nat.Prime 354763) := ⟨Elkies28.K28Q032.datum094.prime⟩
noncomputable def split : SplitData 354763 where
  t0 := Elkies28.K28Q032.datum094.translatedRoot
  t1 := Elkies28.K28Q032.datum095.translatedRoot
  t2 := Elkies28.K28Q032.datum096.translatedRoot
  exponent := Elkies28.K28Q032.datum094.exponent
  root0 := Elkies28.K28Q032.datum094.root
  root1 := Elkies28.K28Q032.datum095.root
  root2 := Elkies28.K28Q032.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30311, by decide⟩ ⟨30312, by decide⟩ ⟨30313, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138694) = [(30311, 2), (30312, 2), (30313, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum094 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum095 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum096 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum094 (mem151 Elkies28.K28Q032.datum094 hm0) ⟨30311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum095 (mem151 Elkies28.K28Q032.datum095 hm1) ⟨30312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum096 (mem151 Elkies28.K28Q032.datum096 hm2) ⟨30313, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138694

namespace Row138695
local instance : Fact (Nat.Prime 354791) := ⟨Elkies28.K28Q032.datum097.prime⟩
noncomputable def split : SplitData 354791 where
  t0 := Elkies28.K28Q032.datum097.translatedRoot
  t1 := Elkies28.K28Q032.datum098.translatedRoot
  t2 := Elkies28.K28Q032.datum099.translatedRoot
  exponent := Elkies28.K28Q032.datum097.exponent
  root0 := Elkies28.K28Q032.datum097.root
  root1 := Elkies28.K28Q032.datum098.root
  root2 := Elkies28.K28Q032.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30314, by decide⟩ ⟨30315, by decide⟩ ⟨30316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138695) = [(30314, 2), (30315, 2), (30316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum097 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum098 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum099 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum097 (mem151 Elkies28.K28Q032.datum097 hm0) ⟨30314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum098 (mem151 Elkies28.K28Q032.datum098 hm1) ⟨30315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum099 (mem151 Elkies28.K28Q032.datum099 hm2) ⟨30316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138695

namespace Row138696
local instance : Fact (Nat.Prime 354883) := ⟨Elkies28.K28Q032.datum103.prime⟩
noncomputable def split : SplitData 354883 where
  t0 := Elkies28.K28Q032.datum103.translatedRoot
  t1 := Elkies28.K28Q032.datum104.translatedRoot
  t2 := Elkies28.K28Q032.datum105.translatedRoot
  exponent := Elkies28.K28Q032.datum103.exponent
  root0 := Elkies28.K28Q032.datum103.root
  root1 := Elkies28.K28Q032.datum104.root
  root2 := Elkies28.K28Q032.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30320, by decide⟩ ⟨30321, by decide⟩ ⟨30322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138696) = [(30320, 2), (30321, 2), (30322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum103 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum104 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum105 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum103 (mem151 Elkies28.K28Q032.datum103 hm0) ⟨30320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum104 (mem151 Elkies28.K28Q032.datum104 hm1) ⟨30321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum105 (mem151 Elkies28.K28Q032.datum105 hm2) ⟨30322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138696

namespace Row138697
local instance : Fact (Nat.Prime 354983) := ⟨Elkies28.K28Q032.datum110.prime⟩
noncomputable def split : SplitData 354983 where
  t0 := Elkies28.K28Q032.datum110.translatedRoot
  t1 := Elkies28.K28Q032.datum111.translatedRoot
  t2 := Elkies28.K28Q032.datum112.translatedRoot
  exponent := Elkies28.K28Q032.datum110.exponent
  root0 := Elkies28.K28Q032.datum110.root
  root1 := Elkies28.K28Q032.datum111.root
  root2 := Elkies28.K28Q032.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30327, by decide⟩ ⟨30328, by decide⟩ ⟨30329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138697) = [(30327, 2), (30328, 2), (30329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum110 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum111 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum112 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum110 (mem151 Elkies28.K28Q032.datum110 hm0) ⟨30327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum111 (mem151 Elkies28.K28Q032.datum111 hm1) ⟨30328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum112 (mem151 Elkies28.K28Q032.datum112 hm2) ⟨30329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138697

namespace Row138698
local instance : Fact (Nat.Prime 355007) := ⟨Elkies28.K28Q032.datum114.prime⟩
noncomputable def split : SplitData 355007 where
  t0 := Elkies28.K28Q032.datum114.translatedRoot
  t1 := Elkies28.K28Q032.datum115.translatedRoot
  t2 := Elkies28.K28Q032.datum116.translatedRoot
  exponent := Elkies28.K28Q032.datum114.exponent
  root0 := Elkies28.K28Q032.datum114.root
  root1 := Elkies28.K28Q032.datum115.root
  root2 := Elkies28.K28Q032.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30331, by decide⟩ ⟨30332, by decide⟩ ⟨30333, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138698) = [(30331, 2), (30332, 2), (30333, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum114 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum115 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum116 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum114 (mem151 Elkies28.K28Q032.datum114 hm0) ⟨30331, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum115 (mem151 Elkies28.K28Q032.datum115 hm1) ⟨30332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum116 (mem151 Elkies28.K28Q032.datum116 hm2) ⟨30333, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138698

namespace Row138699
local instance : Fact (Nat.Prime 355009) := ⟨Elkies28.K28Q032.datum117.prime⟩
noncomputable def split : SplitData 355009 where
  t0 := Elkies28.K28Q032.datum117.translatedRoot
  t1 := Elkies28.K28Q032.datum118.translatedRoot
  t2 := Elkies28.K28Q032.datum119.translatedRoot
  exponent := Elkies28.K28Q032.datum117.exponent
  root0 := Elkies28.K28Q032.datum117.root
  root1 := Elkies28.K28Q032.datum118.root
  root2 := Elkies28.K28Q032.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30334, by decide⟩ ⟨30335, by decide⟩ ⟨30336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138699) = [(30334, 2), (30335, 2), (30336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum117 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum118 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum119 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum117 (mem151 Elkies28.K28Q032.datum117 hm0) ⟨30334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum118 (mem151 Elkies28.K28Q032.datum118 hm1) ⟨30335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum119 (mem151 Elkies28.K28Q032.datum119 hm2) ⟨30336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138699

namespace Row138700
local instance : Fact (Nat.Prime 355109) := ⟨Elkies28.K28Q032.datum125.prime⟩
noncomputable def split : SplitData 355109 where
  t0 := Elkies28.K28Q032.datum125.translatedRoot
  t1 := Elkies28.K28Q032.datum126.translatedRoot
  t2 := Elkies28.K28Q032.datum127.translatedRoot
  exponent := Elkies28.K28Q032.datum125.exponent
  root0 := Elkies28.K28Q032.datum125.root
  root1 := Elkies28.K28Q032.datum126.root
  root2 := Elkies28.K28Q032.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30342, by decide⟩ ⟨30343, by decide⟩ ⟨30344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138700) = [(30342, 2), (30343, 2), (30344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum125 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum126 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum127 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum125 (mem151 Elkies28.K28Q032.datum125 hm0) ⟨30342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum126 (mem151 Elkies28.K28Q032.datum126 hm1) ⟨30343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum127 (mem151 Elkies28.K28Q032.datum127 hm2) ⟨30344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138700

namespace Row138701
local instance : Fact (Nat.Prime 355171) := ⟨Elkies28.K28Q032.datum129.prime⟩
noncomputable def split : SplitData 355171 where
  t0 := Elkies28.K28Q032.datum129.translatedRoot
  t1 := Elkies28.K28Q032.datum130.translatedRoot
  t2 := Elkies28.K28Q032.datum131.translatedRoot
  exponent := Elkies28.K28Q032.datum129.exponent
  root0 := Elkies28.K28Q032.datum129.root
  root1 := Elkies28.K28Q032.datum130.root
  root2 := Elkies28.K28Q032.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30346, by decide⟩ ⟨30347, by decide⟩ ⟨30348, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138701) = [(30346, 2), (30347, 2), (30348, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum129 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum130 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum131 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum129 (mem151 Elkies28.K28Q032.datum129 hm0) ⟨30346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum130 (mem151 Elkies28.K28Q032.datum130 hm1) ⟨30347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum131 (mem151 Elkies28.K28Q032.datum131 hm2) ⟨30348, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138701

namespace Row138702
local instance : Fact (Nat.Prime 355211) := ⟨Elkies28.K28Q032.datum133.prime⟩
noncomputable def split : SplitData 355211 where
  t0 := Elkies28.K28Q032.datum133.translatedRoot
  t1 := Elkies28.K28Q032.datum134.translatedRoot
  t2 := Elkies28.K28Q032.datum135.translatedRoot
  exponent := Elkies28.K28Q032.datum133.exponent
  root0 := Elkies28.K28Q032.datum133.root
  root1 := Elkies28.K28Q032.datum134.root
  root2 := Elkies28.K28Q032.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30350, by decide⟩ ⟨30351, by decide⟩ ⟨30352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138702) = [(30350, 2), (30351, 2), (30352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum133 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum134 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum135 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum133 (mem151 Elkies28.K28Q032.datum133 hm0) ⟨30350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum134 (mem151 Elkies28.K28Q032.datum134 hm1) ⟨30351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum135 (mem151 Elkies28.K28Q032.datum135 hm2) ⟨30352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138702

namespace Row138703
local instance : Fact (Nat.Prime 355321) := ⟨Elkies28.K28Q032.datum137.prime⟩
noncomputable def split : SplitData 355321 where
  t0 := Elkies28.K28Q032.datum137.translatedRoot
  t1 := Elkies28.K28Q032.datum138.translatedRoot
  t2 := Elkies28.K28Q032.datum139.translatedRoot
  exponent := Elkies28.K28Q032.datum137.exponent
  root0 := Elkies28.K28Q032.datum137.root
  root1 := Elkies28.K28Q032.datum138.root
  root2 := Elkies28.K28Q032.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30354, by decide⟩ ⟨30355, by decide⟩ ⟨30356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138703) = [(30354, 2), (30355, 2), (30356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum137 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum138 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum139 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum137 (mem151 Elkies28.K28Q032.datum137 hm0) ⟨30354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum138 (mem151 Elkies28.K28Q032.datum138 hm1) ⟨30355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum139 (mem151 Elkies28.K28Q032.datum139 hm2) ⟨30356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138703

namespace Row138704
local instance : Fact (Nat.Prime 355541) := ⟨Elkies28.K28Q032.datum153.prime⟩
noncomputable def split : SplitData 355541 where
  t0 := Elkies28.K28Q032.datum153.translatedRoot
  t1 := Elkies28.K28Q032.datum154.translatedRoot
  t2 := Elkies28.K28Q032.datum155.translatedRoot
  exponent := Elkies28.K28Q032.datum153.exponent
  root0 := Elkies28.K28Q032.datum153.root
  root1 := Elkies28.K28Q032.datum154.root
  root2 := Elkies28.K28Q032.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30370, by decide⟩ ⟨30371, by decide⟩ ⟨30372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138704) = [(30370, 2), (30371, 2), (30372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum153 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum154 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum155 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum153 (mem151 Elkies28.K28Q032.datum153 hm0) ⟨30370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum154 (mem151 Elkies28.K28Q032.datum154 hm1) ⟨30371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum155 (mem151 Elkies28.K28Q032.datum155 hm2) ⟨30372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138704

namespace Row138705
local instance : Fact (Nat.Prime 355591) := ⟨Elkies28.K28Q032.datum159.prime⟩
noncomputable def split : SplitData 355591 where
  t0 := Elkies28.K28Q032.datum159.translatedRoot
  t1 := Elkies28.K28Q032.datum160.translatedRoot
  t2 := Elkies28.K28Q032.datum161.translatedRoot
  exponent := Elkies28.K28Q032.datum159.exponent
  root0 := Elkies28.K28Q032.datum159.root
  root1 := Elkies28.K28Q032.datum160.root
  root2 := Elkies28.K28Q032.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30376, by decide⟩ ⟨30377, by decide⟩ ⟨30378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138705) = [(30376, 2), (30377, 2), (30378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum159 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum160 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum161 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum159 (mem151 Elkies28.K28Q032.datum159 hm0) ⟨30376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum160 (mem151 Elkies28.K28Q032.datum160 hm1) ⟨30377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum161 (mem151 Elkies28.K28Q032.datum161 hm2) ⟨30378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138705

namespace Row138706
local instance : Fact (Nat.Prime 355721) := ⟨Elkies28.K28Q032.datum168.prime⟩
noncomputable def split : SplitData 355721 where
  t0 := Elkies28.K28Q032.datum168.translatedRoot
  t1 := Elkies28.K28Q032.datum169.translatedRoot
  t2 := Elkies28.K28Q032.datum170.translatedRoot
  exponent := Elkies28.K28Q032.datum168.exponent
  root0 := Elkies28.K28Q032.datum168.root
  root1 := Elkies28.K28Q032.datum169.root
  root2 := Elkies28.K28Q032.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30385, by decide⟩ ⟨30386, by decide⟩ ⟨30387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138706) = [(30385, 2), (30386, 2), (30387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum168 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum169 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum170 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum168 (mem151 Elkies28.K28Q032.datum168 hm0) ⟨30385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum169 (mem151 Elkies28.K28Q032.datum169 hm1) ⟨30386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum170 (mem151 Elkies28.K28Q032.datum170 hm2) ⟨30387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138706

namespace Row138707
local instance : Fact (Nat.Prime 355777) := ⟨Elkies28.K28Q032.datum173.prime⟩
noncomputable def split : SplitData 355777 where
  t0 := Elkies28.K28Q032.datum173.translatedRoot
  t1 := Elkies28.K28Q032.datum174.translatedRoot
  t2 := Elkies28.K28Q032.datum175.translatedRoot
  exponent := Elkies28.K28Q032.datum173.exponent
  root0 := Elkies28.K28Q032.datum173.root
  root1 := Elkies28.K28Q032.datum174.root
  root2 := Elkies28.K28Q032.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30390, by decide⟩ ⟨30391, by decide⟩ ⟨30392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138707) = [(30390, 2), (30391, 2), (30392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum173 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum174 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum175 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum173 (mem151 Elkies28.K28Q032.datum173 hm0) ⟨30390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum174 (mem151 Elkies28.K28Q032.datum174 hm1) ⟨30391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum175 (mem151 Elkies28.K28Q032.datum175 hm2) ⟨30392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138707

namespace Row138708
local instance : Fact (Nat.Prime 355853) := ⟨Elkies28.K28Q032.datum182.prime⟩
noncomputable def split : SplitData 355853 where
  t0 := Elkies28.K28Q032.datum182.translatedRoot
  t1 := Elkies28.K28Q032.datum183.translatedRoot
  t2 := Elkies28.K28Q032.datum184.translatedRoot
  exponent := Elkies28.K28Q032.datum182.exponent
  root0 := Elkies28.K28Q032.datum182.root
  root1 := Elkies28.K28Q032.datum183.root
  root2 := Elkies28.K28Q032.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30399, by decide⟩ ⟨30400, by decide⟩ ⟨30401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138708) = [(30399, 2), (30400, 2), (30401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum182 ∈ Elkies28.K28C151.rawData := by simp [Elkies28.K28C151.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum183 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum184 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum182 (mem151 Elkies28.K28Q032.datum182 hm0) ⟨30399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum183 (mem152 Elkies28.K28Q032.datum183 hm1) ⟨30400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum184 (mem152 Elkies28.K28Q032.datum184 hm2) ⟨30401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138708

namespace Row138709
local instance : Fact (Nat.Prime 355913) := ⟨Elkies28.K28Q032.datum187.prime⟩
noncomputable def split : SplitData 355913 where
  t0 := Elkies28.K28Q032.datum187.translatedRoot
  t1 := Elkies28.K28Q032.datum188.translatedRoot
  t2 := Elkies28.K28Q032.datum189.translatedRoot
  exponent := Elkies28.K28Q032.datum187.exponent
  root0 := Elkies28.K28Q032.datum187.root
  root1 := Elkies28.K28Q032.datum188.root
  root2 := Elkies28.K28Q032.datum189.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30404, by decide⟩ ⟨30405, by decide⟩ ⟨30406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138709) = [(30404, 2), (30405, 2), (30406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum187 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum188 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum189 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum187 (mem152 Elkies28.K28Q032.datum187 hm0) ⟨30404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum188 (mem152 Elkies28.K28Q032.datum188 hm1) ⟨30405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum189 (mem152 Elkies28.K28Q032.datum189 hm2) ⟨30406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138709

namespace Row138710
local instance : Fact (Nat.Prime 356093) := ⟨Elkies28.K28Q032.datum193.prime⟩
noncomputable def split : SplitData 356093 where
  t0 := Elkies28.K28Q032.datum193.translatedRoot
  t1 := Elkies28.K28Q032.datum194.translatedRoot
  t2 := Elkies28.K28Q032.datum195.translatedRoot
  exponent := Elkies28.K28Q032.datum193.exponent
  root0 := Elkies28.K28Q032.datum193.root
  root1 := Elkies28.K28Q032.datum194.root
  root2 := Elkies28.K28Q032.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30410, by decide⟩ ⟨30411, by decide⟩ ⟨30412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138710) = [(30410, 2), (30411, 2), (30412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum193 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum194 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum195 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum193 (mem152 Elkies28.K28Q032.datum193 hm0) ⟨30410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum194 (mem152 Elkies28.K28Q032.datum194 hm1) ⟨30411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum195 (mem152 Elkies28.K28Q032.datum195 hm2) ⟨30412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138710

namespace Row138711
local instance : Fact (Nat.Prime 356129) := ⟨Elkies28.K28Q032.datum199.prime⟩
noncomputable def split : SplitData 356129 where
  t0 := Elkies28.K28Q032.datum199.translatedRoot
  t1 := Elkies28.K28Q032.datum200.translatedRoot
  t2 := Elkies28.K28Q032.datum201.translatedRoot
  exponent := Elkies28.K28Q032.datum199.exponent
  root0 := Elkies28.K28Q032.datum199.root
  root1 := Elkies28.K28Q032.datum200.root
  root2 := Elkies28.K28Q032.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30416, by decide⟩ ⟨30417, by decide⟩ ⟨30418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138711) = [(30416, 2), (30417, 2), (30418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum199 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum200 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum201 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum199 (mem152 Elkies28.K28Q032.datum199 hm0) ⟨30416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum200 (mem152 Elkies28.K28Q032.datum200 hm1) ⟨30417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum201 (mem152 Elkies28.K28Q032.datum201 hm2) ⟨30418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138711

namespace Row138712
local instance : Fact (Nat.Prime 356137) := ⟨Elkies28.K28Q032.datum202.prime⟩
noncomputable def split : SplitData 356137 where
  t0 := Elkies28.K28Q032.datum202.translatedRoot
  t1 := Elkies28.K28Q032.datum203.translatedRoot
  t2 := Elkies28.K28Q032.datum204.translatedRoot
  exponent := Elkies28.K28Q032.datum202.exponent
  root0 := Elkies28.K28Q032.datum202.root
  root1 := Elkies28.K28Q032.datum203.root
  root2 := Elkies28.K28Q032.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30419, by decide⟩ ⟨30420, by decide⟩ ⟨30421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138712) = [(30419, 2), (30420, 2), (30421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum202 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum203 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum204 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum202 (mem152 Elkies28.K28Q032.datum202 hm0) ⟨30419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum203 (mem152 Elkies28.K28Q032.datum203 hm1) ⟨30420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum204 (mem152 Elkies28.K28Q032.datum204 hm2) ⟨30421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138712

namespace Row138713
local instance : Fact (Nat.Prime 356143) := ⟨Elkies28.K28Q032.datum206.prime⟩
noncomputable def split : SplitData 356143 where
  t0 := Elkies28.K28Q032.datum206.translatedRoot
  t1 := Elkies28.K28Q032.datum207.translatedRoot
  t2 := Elkies28.K28Q032.datum208.translatedRoot
  exponent := Elkies28.K28Q032.datum206.exponent
  root0 := Elkies28.K28Q032.datum206.root
  root1 := Elkies28.K28Q032.datum207.root
  root2 := Elkies28.K28Q032.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30423, by decide⟩ ⟨30424, by decide⟩ ⟨30425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138713) = [(30423, 2), (30424, 2), (30425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum206 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum207 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum208 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum206 (mem152 Elkies28.K28Q032.datum206 hm0) ⟨30423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum207 (mem152 Elkies28.K28Q032.datum207 hm1) ⟨30424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum208 (mem152 Elkies28.K28Q032.datum208 hm2) ⟨30425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138713

namespace Row138714
local instance : Fact (Nat.Prime 356197) := ⟨Elkies28.K28Q032.datum210.prime⟩
noncomputable def split : SplitData 356197 where
  t0 := Elkies28.K28Q032.datum210.translatedRoot
  t1 := Elkies28.K28Q032.datum211.translatedRoot
  t2 := Elkies28.K28Q032.datum212.translatedRoot
  exponent := Elkies28.K28Q032.datum210.exponent
  root0 := Elkies28.K28Q032.datum210.root
  root1 := Elkies28.K28Q032.datum211.root
  root2 := Elkies28.K28Q032.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30427, by decide⟩ ⟨30428, by decide⟩ ⟨30429, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138714) = [(30427, 2), (30428, 2), (30429, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum210 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum211 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum212 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum210 (mem152 Elkies28.K28Q032.datum210 hm0) ⟨30427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum211 (mem152 Elkies28.K28Q032.datum211 hm1) ⟨30428, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum212 (mem152 Elkies28.K28Q032.datum212 hm2) ⟨30429, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138714

namespace Row138715
local instance : Fact (Nat.Prime 356327) := ⟨Elkies28.K28Q032.datum217.prime⟩
noncomputable def split : SplitData 356327 where
  t0 := Elkies28.K28Q032.datum217.translatedRoot
  t1 := Elkies28.K28Q032.datum218.translatedRoot
  t2 := Elkies28.K28Q032.datum219.translatedRoot
  exponent := Elkies28.K28Q032.datum217.exponent
  root0 := Elkies28.K28Q032.datum217.root
  root1 := Elkies28.K28Q032.datum218.root
  root2 := Elkies28.K28Q032.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30434, by decide⟩ ⟨30435, by decide⟩ ⟨30436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138715) = [(30434, 2), (30435, 2), (30436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum217 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum218 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum219 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum217 (mem152 Elkies28.K28Q032.datum217 hm0) ⟨30434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum218 (mem152 Elkies28.K28Q032.datum218 hm1) ⟨30435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum219 (mem152 Elkies28.K28Q032.datum219 hm2) ⟨30436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138715

namespace Row138716
local instance : Fact (Nat.Prime 356399) := ⟨Elkies28.K28Q032.datum222.prime⟩
noncomputable def split : SplitData 356399 where
  t0 := Elkies28.K28Q032.datum222.translatedRoot
  t1 := Elkies28.K28Q032.datum223.translatedRoot
  t2 := Elkies28.K28Q032.datum224.translatedRoot
  exponent := Elkies28.K28Q032.datum222.exponent
  root0 := Elkies28.K28Q032.datum222.root
  root1 := Elkies28.K28Q032.datum223.root
  root2 := Elkies28.K28Q032.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30439, by decide⟩ ⟨30440, by decide⟩ ⟨30441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138716) = [(30439, 2), (30440, 2), (30441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum222 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum223 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum224 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum222 (mem152 Elkies28.K28Q032.datum222 hm0) ⟨30439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum223 (mem152 Elkies28.K28Q032.datum223 hm1) ⟨30440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum224 (mem152 Elkies28.K28Q032.datum224 hm2) ⟨30441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138716

namespace Row138717
local instance : Fact (Nat.Prime 356453) := ⟨Elkies28.K28Q032.datum227.prime⟩
noncomputable def split : SplitData 356453 where
  t0 := Elkies28.K28Q032.datum227.translatedRoot
  t1 := Elkies28.K28Q032.datum228.translatedRoot
  t2 := Elkies28.K28Q032.datum229.translatedRoot
  exponent := Elkies28.K28Q032.datum227.exponent
  root0 := Elkies28.K28Q032.datum227.root
  root1 := Elkies28.K28Q032.datum228.root
  root2 := Elkies28.K28Q032.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30444, by decide⟩ ⟨30445, by decide⟩ ⟨30446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138717) = [(30444, 2), (30445, 2), (30446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum227 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum228 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum229 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum227 (mem152 Elkies28.K28Q032.datum227 hm0) ⟨30444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum228 (mem152 Elkies28.K28Q032.datum228 hm1) ⟨30445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum229 (mem152 Elkies28.K28Q032.datum229 hm2) ⟨30446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138717

namespace Row138718
local instance : Fact (Nat.Prime 356821) := ⟨Elkies28.K28Q032.datum242.prime⟩
noncomputable def split : SplitData 356821 where
  t0 := Elkies28.K28Q032.datum242.translatedRoot
  t1 := Elkies28.K28Q032.datum243.translatedRoot
  t2 := Elkies28.K28Q032.datum244.translatedRoot
  exponent := Elkies28.K28Q032.datum242.exponent
  root0 := Elkies28.K28Q032.datum242.root
  root1 := Elkies28.K28Q032.datum243.root
  root2 := Elkies28.K28Q032.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30459, by decide⟩ ⟨30460, by decide⟩ ⟨30461, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138718) = [(30459, 2), (30460, 2), (30461, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum242 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum243 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum244 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum242 (mem152 Elkies28.K28Q032.datum242 hm0) ⟨30459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum243 (mem152 Elkies28.K28Q032.datum243 hm1) ⟨30460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum244 (mem152 Elkies28.K28Q032.datum244 hm2) ⟨30461, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138718

namespace Row138719
local instance : Fact (Nat.Prime 356969) := ⟨Elkies28.K28Q032.datum251.prime⟩
noncomputable def split : SplitData 356969 where
  t0 := Elkies28.K28Q032.datum251.translatedRoot
  t1 := Elkies28.K28Q032.datum252.translatedRoot
  t2 := Elkies28.K28Q032.datum253.translatedRoot
  exponent := Elkies28.K28Q032.datum251.exponent
  root0 := Elkies28.K28Q032.datum251.root
  root1 := Elkies28.K28Q032.datum252.root
  root2 := Elkies28.K28Q032.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30468, by decide⟩ ⟨30469, by decide⟩ ⟨30470, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138719) = [(30468, 2), (30469, 2), (30470, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum251 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum252 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum253 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum251 (mem152 Elkies28.K28Q032.datum251 hm0) ⟨30468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum252 (mem152 Elkies28.K28Q032.datum252 hm1) ⟨30469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum253 (mem152 Elkies28.K28Q032.datum253 hm2) ⟨30470, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138719

namespace Row138720
local instance : Fact (Nat.Prime 356999) := ⟨Elkies28.K28Q032.datum256.prime⟩
noncomputable def split : SplitData 356999 where
  t0 := Elkies28.K28Q032.datum256.translatedRoot
  t1 := Elkies28.K28Q032.datum257.translatedRoot
  t2 := Elkies28.K28Q032.datum258.translatedRoot
  exponent := Elkies28.K28Q032.datum256.exponent
  root0 := Elkies28.K28Q032.datum256.root
  root1 := Elkies28.K28Q032.datum257.root
  root2 := Elkies28.K28Q032.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30473, by decide⟩ ⟨30474, by decide⟩ ⟨30475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138720) = [(30473, 2), (30474, 2), (30475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum256 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum257 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum258 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum256 (mem152 Elkies28.K28Q032.datum256 hm0) ⟨30473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum257 (mem152 Elkies28.K28Q032.datum257 hm1) ⟨30474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum258 (mem152 Elkies28.K28Q032.datum258 hm2) ⟨30475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138720

namespace Row138721
local instance : Fact (Nat.Prime 357031) := ⟨Elkies28.K28Q032.datum259.prime⟩
noncomputable def split : SplitData 357031 where
  t0 := Elkies28.K28Q032.datum259.translatedRoot
  t1 := Elkies28.K28Q032.datum260.translatedRoot
  t2 := Elkies28.K28Q032.datum261.translatedRoot
  exponent := Elkies28.K28Q032.datum259.exponent
  root0 := Elkies28.K28Q032.datum259.root
  root1 := Elkies28.K28Q032.datum260.root
  root2 := Elkies28.K28Q032.datum261.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30476, by decide⟩ ⟨30477, by decide⟩ ⟨30478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138721) = [(30476, 2), (30477, 2), (30478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum259 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum260 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum261 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum259 (mem152 Elkies28.K28Q032.datum259 hm0) ⟨30476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum260 (mem152 Elkies28.K28Q032.datum260 hm1) ⟨30477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum261 (mem152 Elkies28.K28Q032.datum261 hm2) ⟨30478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138721

namespace Row138722
local instance : Fact (Nat.Prime 357109) := ⟨Elkies28.K28Q032.datum267.prime⟩
noncomputable def split : SplitData 357109 where
  t0 := Elkies28.K28Q032.datum267.translatedRoot
  t1 := Elkies28.K28Q032.datum268.translatedRoot
  t2 := Elkies28.K28Q032.datum269.translatedRoot
  exponent := Elkies28.K28Q032.datum267.exponent
  root0 := Elkies28.K28Q032.datum267.root
  root1 := Elkies28.K28Q032.datum268.root
  root2 := Elkies28.K28Q032.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30484, by decide⟩ ⟨30485, by decide⟩ ⟨30486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138722) = [(30484, 2), (30485, 2), (30486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum267 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum268 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum269 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum267 (mem152 Elkies28.K28Q032.datum267 hm0) ⟨30484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum268 (mem152 Elkies28.K28Q032.datum268 hm1) ⟨30485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum269 (mem152 Elkies28.K28Q032.datum269 hm2) ⟨30486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138722

namespace Row138723
local instance : Fact (Nat.Prime 357197) := ⟨Elkies28.K28Q032.datum272.prime⟩
noncomputable def split : SplitData 357197 where
  t0 := Elkies28.K28Q032.datum272.translatedRoot
  t1 := Elkies28.K28Q032.datum273.translatedRoot
  t2 := Elkies28.K28Q032.datum274.translatedRoot
  exponent := Elkies28.K28Q032.datum272.exponent
  root0 := Elkies28.K28Q032.datum272.root
  root1 := Elkies28.K28Q032.datum273.root
  root2 := Elkies28.K28Q032.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30489, by decide⟩ ⟨30490, by decide⟩ ⟨30491, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138723) = [(30489, 2), (30490, 2), (30491, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum272 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum273 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum274 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum272 (mem152 Elkies28.K28Q032.datum272 hm0) ⟨30489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum273 (mem152 Elkies28.K28Q032.datum273 hm1) ⟨30490, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum274 (mem152 Elkies28.K28Q032.datum274 hm2) ⟨30491, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138723

namespace Row138724
local instance : Fact (Nat.Prime 357239) := ⟨Elkies28.K28Q032.datum277.prime⟩
noncomputable def split : SplitData 357239 where
  t0 := Elkies28.K28Q032.datum277.translatedRoot
  t1 := Elkies28.K28Q032.datum278.translatedRoot
  t2 := Elkies28.K28Q032.datum279.translatedRoot
  exponent := Elkies28.K28Q032.datum277.exponent
  root0 := Elkies28.K28Q032.datum277.root
  root1 := Elkies28.K28Q032.datum278.root
  root2 := Elkies28.K28Q032.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30494, by decide⟩ ⟨30495, by decide⟩ ⟨30496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138724) = [(30494, 2), (30495, 2), (30496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum277 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum278 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum279 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum277 (mem152 Elkies28.K28Q032.datum277 hm0) ⟨30494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum278 (mem152 Elkies28.K28Q032.datum278 hm1) ⟨30495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum279 (mem152 Elkies28.K28Q032.datum279 hm2) ⟨30496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138724

namespace Row138725
local instance : Fact (Nat.Prime 357293) := ⟨Elkies28.K28Q032.datum283.prime⟩
noncomputable def split : SplitData 357293 where
  t0 := Elkies28.K28Q032.datum283.translatedRoot
  t1 := Elkies28.K28Q032.datum284.translatedRoot
  t2 := Elkies28.K28Q032.datum285.translatedRoot
  exponent := Elkies28.K28Q032.datum283.exponent
  root0 := Elkies28.K28Q032.datum283.root
  root1 := Elkies28.K28Q032.datum284.root
  root2 := Elkies28.K28Q032.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30500, by decide⟩ ⟨30501, by decide⟩ ⟨30502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138725) = [(30500, 2), (30501, 2), (30502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum283 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum284 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum285 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum283 (mem152 Elkies28.K28Q032.datum283 hm0) ⟨30500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum284 (mem152 Elkies28.K28Q032.datum284 hm1) ⟨30501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum285 (mem152 Elkies28.K28Q032.datum285 hm2) ⟨30502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138725

namespace Row138726
local instance : Fact (Nat.Prime 357389) := ⟨Elkies28.K28Q032.datum289.prime⟩
noncomputable def split : SplitData 357389 where
  t0 := Elkies28.K28Q032.datum289.translatedRoot
  t1 := Elkies28.K28Q032.datum290.translatedRoot
  t2 := Elkies28.K28Q032.datum291.translatedRoot
  exponent := Elkies28.K28Q032.datum289.exponent
  root0 := Elkies28.K28Q032.datum289.root
  root1 := Elkies28.K28Q032.datum290.root
  root2 := Elkies28.K28Q032.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30506, by decide⟩ ⟨30507, by decide⟩ ⟨30508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138726) = [(30506, 2), (30507, 2), (30508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum289 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum290 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum291 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum289 (mem152 Elkies28.K28Q032.datum289 hm0) ⟨30506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum290 (mem152 Elkies28.K28Q032.datum290 hm1) ⟨30507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum291 (mem152 Elkies28.K28Q032.datum291 hm2) ⟨30508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138726

namespace Row138727
local instance : Fact (Nat.Prime 357563) := ⟨Elkies28.K28Q032.datum299.prime⟩
noncomputable def split : SplitData 357563 where
  t0 := Elkies28.K28Q032.datum299.translatedRoot
  t1 := Elkies28.K28Q032.datum300.translatedRoot
  t2 := Elkies28.K28Q032.datum301.translatedRoot
  exponent := Elkies28.K28Q032.datum299.exponent
  root0 := Elkies28.K28Q032.datum299.root
  root1 := Elkies28.K28Q032.datum300.root
  root2 := Elkies28.K28Q032.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30516, by decide⟩ ⟨30517, by decide⟩ ⟨30518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138727) = [(30516, 2), (30517, 2), (30518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum299 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum300 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum301 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum299 (mem152 Elkies28.K28Q032.datum299 hm0) ⟨30516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum300 (mem152 Elkies28.K28Q032.datum300 hm1) ⟨30517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum301 (mem152 Elkies28.K28Q032.datum301 hm2) ⟨30518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138727

namespace Row138728
local instance : Fact (Nat.Prime 357583) := ⟨Elkies28.K28Q032.datum303.prime⟩
noncomputable def split : SplitData 357583 where
  t0 := Elkies28.K28Q032.datum303.translatedRoot
  t1 := Elkies28.K28Q032.datum304.translatedRoot
  t2 := Elkies28.K28Q032.datum305.translatedRoot
  exponent := Elkies28.K28Q032.datum303.exponent
  root0 := Elkies28.K28Q032.datum303.root
  root1 := Elkies28.K28Q032.datum304.root
  root2 := Elkies28.K28Q032.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30520, by decide⟩ ⟨30521, by decide⟩ ⟨30522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138728) = [(30520, 2), (30521, 2), (30522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum303 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum304 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum305 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum303 (mem152 Elkies28.K28Q032.datum303 hm0) ⟨30520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum304 (mem152 Elkies28.K28Q032.datum304 hm1) ⟨30521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum305 (mem152 Elkies28.K28Q032.datum305 hm2) ⟨30522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138728

namespace Row138729
local instance : Fact (Nat.Prime 357611) := ⟨Elkies28.K28Q032.datum308.prime⟩
noncomputable def split : SplitData 357611 where
  t0 := Elkies28.K28Q032.datum308.translatedRoot
  t1 := Elkies28.K28Q032.datum309.translatedRoot
  t2 := Elkies28.K28Q032.datum310.translatedRoot
  exponent := Elkies28.K28Q032.datum308.exponent
  root0 := Elkies28.K28Q032.datum308.root
  root1 := Elkies28.K28Q032.datum309.root
  root2 := Elkies28.K28Q032.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30525, by decide⟩ ⟨30526, by decide⟩ ⟨30527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138729) = [(30525, 2), (30526, 2), (30527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum308 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum309 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum310 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum308 (mem152 Elkies28.K28Q032.datum308 hm0) ⟨30525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum309 (mem152 Elkies28.K28Q032.datum309 hm1) ⟨30526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum310 (mem152 Elkies28.K28Q032.datum310 hm2) ⟨30527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138729

namespace Row138730
local instance : Fact (Nat.Prime 357767) := ⟨Elkies28.K28Q032.datum321.prime⟩
noncomputable def split : SplitData 357767 where
  t0 := Elkies28.K28Q032.datum321.translatedRoot
  t1 := Elkies28.K28Q032.datum322.translatedRoot
  t2 := Elkies28.K28Q032.datum323.translatedRoot
  exponent := Elkies28.K28Q032.datum321.exponent
  root0 := Elkies28.K28Q032.datum321.root
  root1 := Elkies28.K28Q032.datum322.root
  root2 := Elkies28.K28Q032.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30538, by decide⟩ ⟨30539, by decide⟩ ⟨30540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138730) = [(30538, 2), (30539, 2), (30540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum321 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum322 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum323 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum321 (mem152 Elkies28.K28Q032.datum321 hm0) ⟨30538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum322 (mem152 Elkies28.K28Q032.datum322 hm1) ⟨30539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum323 (mem152 Elkies28.K28Q032.datum323 hm2) ⟨30540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138730

namespace Row138731
local instance : Fact (Nat.Prime 357781) := ⟨Elkies28.K28Q032.datum324.prime⟩
noncomputable def split : SplitData 357781 where
  t0 := Elkies28.K28Q032.datum324.translatedRoot
  t1 := Elkies28.K28Q032.datum325.translatedRoot
  t2 := Elkies28.K28Q032.datum326.translatedRoot
  exponent := Elkies28.K28Q032.datum324.exponent
  root0 := Elkies28.K28Q032.datum324.root
  root1 := Elkies28.K28Q032.datum325.root
  root2 := Elkies28.K28Q032.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30541, by decide⟩ ⟨30542, by decide⟩ ⟨30543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138731) = [(30541, 2), (30542, 2), (30543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum324 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum325 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum326 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum324 (mem152 Elkies28.K28Q032.datum324 hm0) ⟨30541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum325 (mem152 Elkies28.K28Q032.datum325 hm1) ⟨30542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum326 (mem152 Elkies28.K28Q032.datum326 hm2) ⟨30543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138731

namespace Row138732
local instance : Fact (Nat.Prime 357809) := ⟨Elkies28.K28Q032.datum329.prime⟩
noncomputable def split : SplitData 357809 where
  t0 := Elkies28.K28Q032.datum329.translatedRoot
  t1 := Elkies28.K28Q032.datum330.translatedRoot
  t2 := Elkies28.K28Q032.datum331.translatedRoot
  exponent := Elkies28.K28Q032.datum329.exponent
  root0 := Elkies28.K28Q032.datum329.root
  root1 := Elkies28.K28Q032.datum330.root
  root2 := Elkies28.K28Q032.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30546, by decide⟩ ⟨30547, by decide⟩ ⟨30548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138732) = [(30546, 2), (30547, 2), (30548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum329 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum330 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum331 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum329 (mem152 Elkies28.K28Q032.datum329 hm0) ⟨30546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum330 (mem152 Elkies28.K28Q032.datum330 hm1) ⟨30547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum331 (mem152 Elkies28.K28Q032.datum331 hm2) ⟨30548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138732

namespace Row138733
local instance : Fact (Nat.Prime 358159) := ⟨Elkies28.K28Q032.datum344.prime⟩
noncomputable def split : SplitData 358159 where
  t0 := Elkies28.K28Q032.datum344.translatedRoot
  t1 := Elkies28.K28Q032.datum345.translatedRoot
  t2 := Elkies28.K28Q032.datum346.translatedRoot
  exponent := Elkies28.K28Q032.datum344.exponent
  root0 := Elkies28.K28Q032.datum344.root
  root1 := Elkies28.K28Q032.datum345.root
  root2 := Elkies28.K28Q032.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30561, by decide⟩ ⟨30562, by decide⟩ ⟨30563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138733) = [(30561, 2), (30562, 2), (30563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum344 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum345 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum346 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum344 (mem152 Elkies28.K28Q032.datum344 hm0) ⟨30561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum345 (mem152 Elkies28.K28Q032.datum345 hm1) ⟨30562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum346 (mem152 Elkies28.K28Q032.datum346 hm2) ⟨30563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138733

namespace Row138734
local instance : Fact (Nat.Prime 358213) := ⟨Elkies28.K28Q032.datum349.prime⟩
noncomputable def split : SplitData 358213 where
  t0 := Elkies28.K28Q032.datum349.translatedRoot
  t1 := Elkies28.K28Q032.datum350.translatedRoot
  t2 := Elkies28.K28Q032.datum351.translatedRoot
  exponent := Elkies28.K28Q032.datum349.exponent
  root0 := Elkies28.K28Q032.datum349.root
  root1 := Elkies28.K28Q032.datum350.root
  root2 := Elkies28.K28Q032.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30566, by decide⟩ ⟨30567, by decide⟩ ⟨30568, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138734) = [(30566, 2), (30567, 2), (30568, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum349 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum350 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum351 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum349 (mem152 Elkies28.K28Q032.datum349 hm0) ⟨30566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum350 (mem152 Elkies28.K28Q032.datum350 hm1) ⟨30567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum351 (mem152 Elkies28.K28Q032.datum351 hm2) ⟨30568, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138734

namespace Row138735
local instance : Fact (Nat.Prime 358229) := ⟨Elkies28.K28Q032.datum354.prime⟩
noncomputable def split : SplitData 358229 where
  t0 := Elkies28.K28Q032.datum354.translatedRoot
  t1 := Elkies28.K28Q032.datum355.translatedRoot
  t2 := Elkies28.K28Q032.datum356.translatedRoot
  exponent := Elkies28.K28Q032.datum354.exponent
  root0 := Elkies28.K28Q032.datum354.root
  root1 := Elkies28.K28Q032.datum355.root
  root2 := Elkies28.K28Q032.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30571, by decide⟩ ⟨30572, by decide⟩ ⟨30573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138735) = [(30571, 2), (30572, 2), (30573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum354 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum355 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum356 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum354 (mem152 Elkies28.K28Q032.datum354 hm0) ⟨30571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum355 (mem152 Elkies28.K28Q032.datum355 hm1) ⟨30572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum356 (mem152 Elkies28.K28Q032.datum356 hm2) ⟨30573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138735

namespace Row138736
local instance : Fact (Nat.Prime 358243) := ⟨Elkies28.K28Q032.datum357.prime⟩
noncomputable def split : SplitData 358243 where
  t0 := Elkies28.K28Q032.datum357.translatedRoot
  t1 := Elkies28.K28Q032.datum358.translatedRoot
  t2 := Elkies28.K28Q032.datum359.translatedRoot
  exponent := Elkies28.K28Q032.datum357.exponent
  root0 := Elkies28.K28Q032.datum357.root
  root1 := Elkies28.K28Q032.datum358.root
  root2 := Elkies28.K28Q032.datum359.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30574, by decide⟩ ⟨30575, by decide⟩ ⟨30576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138736) = [(30574, 2), (30575, 2), (30576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum357 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum358 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum359 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum357 (mem152 Elkies28.K28Q032.datum357 hm0) ⟨30574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum358 (mem152 Elkies28.K28Q032.datum358 hm1) ⟨30575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum359 (mem152 Elkies28.K28Q032.datum359 hm2) ⟨30576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138736

namespace Row138737
local instance : Fact (Nat.Prime 358291) := ⟨Elkies28.K28Q032.datum362.prime⟩
noncomputable def split : SplitData 358291 where
  t0 := Elkies28.K28Q032.datum362.translatedRoot
  t1 := Elkies28.K28Q032.datum363.translatedRoot
  t2 := Elkies28.K28Q032.datum364.translatedRoot
  exponent := Elkies28.K28Q032.datum362.exponent
  root0 := Elkies28.K28Q032.datum362.root
  root1 := Elkies28.K28Q032.datum363.root
  root2 := Elkies28.K28Q032.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30579, by decide⟩ ⟨30580, by decide⟩ ⟨30581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138737) = [(30579, 2), (30580, 2), (30581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum362 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum363 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum364 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum362 (mem152 Elkies28.K28Q032.datum362 hm0) ⟨30579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum363 (mem152 Elkies28.K28Q032.datum363 hm1) ⟨30580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum364 (mem152 Elkies28.K28Q032.datum364 hm2) ⟨30581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138737

namespace Row138738
local instance : Fact (Nat.Prime 358331) := ⟨Elkies28.K28Q032.datum368.prime⟩
noncomputable def split : SplitData 358331 where
  t0 := Elkies28.K28Q032.datum368.translatedRoot
  t1 := Elkies28.K28Q032.datum369.translatedRoot
  t2 := Elkies28.K28Q032.datum370.translatedRoot
  exponent := Elkies28.K28Q032.datum368.exponent
  root0 := Elkies28.K28Q032.datum368.root
  root1 := Elkies28.K28Q032.datum369.root
  root2 := Elkies28.K28Q032.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30585, by decide⟩ ⟨30586, by decide⟩ ⟨30587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138738) = [(30585, 2), (30586, 2), (30587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum368 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum369 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum370 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum368 (mem152 Elkies28.K28Q032.datum368 hm0) ⟨30585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum369 (mem152 Elkies28.K28Q032.datum369 hm1) ⟨30586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum370 (mem152 Elkies28.K28Q032.datum370 hm2) ⟨30587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138738

namespace Row138739
local instance : Fact (Nat.Prime 358373) := ⟨Elkies28.K28Q032.datum371.prime⟩
noncomputable def split : SplitData 358373 where
  t0 := Elkies28.K28Q032.datum371.translatedRoot
  t1 := Elkies28.K28Q032.datum372.translatedRoot
  t2 := Elkies28.K28Q032.datum373.translatedRoot
  exponent := Elkies28.K28Q032.datum371.exponent
  root0 := Elkies28.K28Q032.datum371.root
  root1 := Elkies28.K28Q032.datum372.root
  root2 := Elkies28.K28Q032.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30588, by decide⟩ ⟨30589, by decide⟩ ⟨30590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138739) = [(30588, 2), (30589, 2), (30590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum371 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum372 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum373 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum371 (mem152 Elkies28.K28Q032.datum371 hm0) ⟨30588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum372 (mem152 Elkies28.K28Q032.datum372 hm1) ⟨30589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum373 (mem152 Elkies28.K28Q032.datum373 hm2) ⟨30590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138739

namespace Row138740
local instance : Fact (Nat.Prime 358571) := ⟨Elkies28.K28Q032.datum381.prime⟩
noncomputable def split : SplitData 358571 where
  t0 := Elkies28.K28Q032.datum381.translatedRoot
  t1 := Elkies28.K28Q032.datum382.translatedRoot
  t2 := Elkies28.K28Q032.datum383.translatedRoot
  exponent := Elkies28.K28Q032.datum381.exponent
  root0 := Elkies28.K28Q032.datum381.root
  root1 := Elkies28.K28Q032.datum382.root
  root2 := Elkies28.K28Q032.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30598, by decide⟩ ⟨30599, by decide⟩ ⟨30600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138740) = [(30598, 2), (30599, 2), (30600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum381 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum382 ∈ Elkies28.K28C152.rawData := by simp [Elkies28.K28C152.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum383 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum381 (mem152 Elkies28.K28Q032.datum381 hm0) ⟨30598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum382 (mem152 Elkies28.K28Q032.datum382 hm1) ⟨30599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum383 (mem153 Elkies28.K28Q032.datum383 hm2) ⟨30600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138740

namespace Row138741
local instance : Fact (Nat.Prime 358573) := ⟨Elkies28.K28Q032.datum384.prime⟩
noncomputable def split : SplitData 358573 where
  t0 := Elkies28.K28Q032.datum384.translatedRoot
  t1 := Elkies28.K28Q032.datum385.translatedRoot
  t2 := Elkies28.K28Q032.datum386.translatedRoot
  exponent := Elkies28.K28Q032.datum384.exponent
  root0 := Elkies28.K28Q032.datum384.root
  root1 := Elkies28.K28Q032.datum385.root
  root2 := Elkies28.K28Q032.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30601, by decide⟩ ⟨30602, by decide⟩ ⟨30603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138741) = [(30601, 2), (30602, 2), (30603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum384 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum385 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum386 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum384 (mem153 Elkies28.K28Q032.datum384 hm0) ⟨30601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum385 (mem153 Elkies28.K28Q032.datum385 hm1) ⟨30602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum386 (mem153 Elkies28.K28Q032.datum386 hm2) ⟨30603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138741

namespace Row138742
local instance : Fact (Nat.Prime 358597) := ⟨Elkies28.K28Q032.datum388.prime⟩
noncomputable def split : SplitData 358597 where
  t0 := Elkies28.K28Q032.datum388.translatedRoot
  t1 := Elkies28.K28Q032.datum389.translatedRoot
  t2 := Elkies28.K28Q032.datum390.translatedRoot
  exponent := Elkies28.K28Q032.datum388.exponent
  root0 := Elkies28.K28Q032.datum388.root
  root1 := Elkies28.K28Q032.datum389.root
  root2 := Elkies28.K28Q032.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30605, by decide⟩ ⟨30606, by decide⟩ ⟨30607, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138742) = [(30605, 2), (30606, 2), (30607, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum388 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum389 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum390 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum388 (mem153 Elkies28.K28Q032.datum388 hm0) ⟨30605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum389 (mem153 Elkies28.K28Q032.datum389 hm1) ⟨30606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum390 (mem153 Elkies28.K28Q032.datum390 hm2) ⟨30607, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138742

namespace Row138743
local instance : Fact (Nat.Prime 358613) := ⟨Elkies28.K28Q032.datum392.prime⟩
noncomputable def split : SplitData 358613 where
  t0 := Elkies28.K28Q032.datum392.translatedRoot
  t1 := Elkies28.K28Q032.datum393.translatedRoot
  t2 := Elkies28.K28Q032.datum394.translatedRoot
  exponent := Elkies28.K28Q032.datum392.exponent
  root0 := Elkies28.K28Q032.datum392.root
  root1 := Elkies28.K28Q032.datum393.root
  root2 := Elkies28.K28Q032.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30609, by decide⟩ ⟨30610, by decide⟩ ⟨30611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138743) = [(30609, 2), (30610, 2), (30611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum392 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum393 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q032.datum394 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q032.datum392 (mem153 Elkies28.K28Q032.datum392 hm0) ⟨30609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum393 (mem153 Elkies28.K28Q032.datum393 hm1) ⟨30610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q032.datum394 (mem153 Elkies28.K28Q032.datum394 hm2) ⟨30611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138743

namespace Row138744
local instance : Fact (Nat.Prime 358711) := ⟨Elkies28.K28Q033.datum001.prime⟩
noncomputable def split : SplitData 358711 where
  t0 := Elkies28.K28Q033.datum001.translatedRoot
  t1 := Elkies28.K28Q033.datum002.translatedRoot
  t2 := Elkies28.K28Q033.datum003.translatedRoot
  exponent := Elkies28.K28Q033.datum001.exponent
  root0 := Elkies28.K28Q033.datum001.root
  root1 := Elkies28.K28Q033.datum002.root
  root2 := Elkies28.K28Q033.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30618, by decide⟩ ⟨30619, by decide⟩ ⟨30620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138744) = [(30618, 2), (30619, 2), (30620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum001 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum002 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum003 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum001 (mem153 Elkies28.K28Q033.datum001 hm0) ⟨30618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum002 (mem153 Elkies28.K28Q033.datum002 hm1) ⟨30619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum003 (mem153 Elkies28.K28Q033.datum003 hm2) ⟨30620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138744

namespace Row138745
local instance : Fact (Nat.Prime 358769) := ⟨Elkies28.K28Q033.datum007.prime⟩
noncomputable def split : SplitData 358769 where
  t0 := Elkies28.K28Q033.datum007.translatedRoot
  t1 := Elkies28.K28Q033.datum008.translatedRoot
  t2 := Elkies28.K28Q033.datum009.translatedRoot
  exponent := Elkies28.K28Q033.datum007.exponent
  root0 := Elkies28.K28Q033.datum007.root
  root1 := Elkies28.K28Q033.datum008.root
  root2 := Elkies28.K28Q033.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30624, by decide⟩ ⟨30625, by decide⟩ ⟨30626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138745) = [(30624, 2), (30625, 2), (30626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum007 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum008 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum009 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum007 (mem153 Elkies28.K28Q033.datum007 hm0) ⟨30624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum008 (mem153 Elkies28.K28Q033.datum008 hm1) ⟨30625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum009 (mem153 Elkies28.K28Q033.datum009 hm2) ⟨30626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138745

namespace Row138746
local instance : Fact (Nat.Prime 358867) := ⟨Elkies28.K28Q033.datum015.prime⟩
noncomputable def split : SplitData 358867 where
  t0 := Elkies28.K28Q033.datum015.translatedRoot
  t1 := Elkies28.K28Q033.datum016.translatedRoot
  t2 := Elkies28.K28Q033.datum017.translatedRoot
  exponent := Elkies28.K28Q033.datum015.exponent
  root0 := Elkies28.K28Q033.datum015.root
  root1 := Elkies28.K28Q033.datum016.root
  root2 := Elkies28.K28Q033.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30632, by decide⟩ ⟨30633, by decide⟩ ⟨30634, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138746) = [(30632, 2), (30633, 2), (30634, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum015 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum016 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum017 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum015 (mem153 Elkies28.K28Q033.datum015 hm0) ⟨30632, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum016 (mem153 Elkies28.K28Q033.datum016 hm1) ⟨30633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum017 (mem153 Elkies28.K28Q033.datum017 hm2) ⟨30634, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138746

namespace Row138747
local instance : Fact (Nat.Prime 358903) := ⟨Elkies28.K28Q033.datum020.prime⟩
noncomputable def split : SplitData 358903 where
  t0 := Elkies28.K28Q033.datum020.translatedRoot
  t1 := Elkies28.K28Q033.datum021.translatedRoot
  t2 := Elkies28.K28Q033.datum022.translatedRoot
  exponent := Elkies28.K28Q033.datum020.exponent
  root0 := Elkies28.K28Q033.datum020.root
  root1 := Elkies28.K28Q033.datum021.root
  root2 := Elkies28.K28Q033.datum022.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨30637, by decide⟩ ⟨30638, by decide⟩ ⟨30639, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138747) = [(30637, 2), (30638, 2), (30639, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum020 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum021 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q033.datum022 ∈ Elkies28.K28C153.rawData := by simp [Elkies28.K28C153.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q033.datum020 (mem153 Elkies28.K28Q033.datum020 hm0) ⟨30637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum021 (mem153 Elkies28.K28Q033.datum021 hm1) ⟨30638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q033.datum022 (mem153 Elkies28.K28Q033.datum022 hm2) ⟨30639, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138747

def part000 : List (Fin 149155) := [rowFin 138648, rowFin 138649, rowFin 138650, rowFin 138651, rowFin 138652, rowFin 138653, rowFin 138654, rowFin 138655, rowFin 138656, rowFin 138657]

def part001 : List (Fin 149155) := [rowFin 138658, rowFin 138659, rowFin 138660, rowFin 138661, rowFin 138662, rowFin 138663, rowFin 138664, rowFin 138665, rowFin 138666, rowFin 138667]

def part002 : List (Fin 149155) := [rowFin 138668, rowFin 138669, rowFin 138670, rowFin 138671, rowFin 138672, rowFin 138673, rowFin 138674, rowFin 138675, rowFin 138676, rowFin 138677]

def part003 : List (Fin 149155) := [rowFin 138678, rowFin 138679, rowFin 138680, rowFin 138681, rowFin 138682, rowFin 138683, rowFin 138684, rowFin 138685, rowFin 138686, rowFin 138687]

def part004 : List (Fin 149155) := [rowFin 138688, rowFin 138689, rowFin 138690, rowFin 138691, rowFin 138692, rowFin 138693, rowFin 138694, rowFin 138695, rowFin 138696, rowFin 138697]

def part005 : List (Fin 149155) := [rowFin 138698, rowFin 138699, rowFin 138700, rowFin 138701, rowFin 138702, rowFin 138703, rowFin 138704, rowFin 138705, rowFin 138706, rowFin 138707]

def part006 : List (Fin 149155) := [rowFin 138708, rowFin 138709, rowFin 138710, rowFin 138711, rowFin 138712, rowFin 138713, rowFin 138714, rowFin 138715, rowFin 138716, rowFin 138717]

def part007 : List (Fin 149155) := [rowFin 138718, rowFin 138719, rowFin 138720, rowFin 138721, rowFin 138722, rowFin 138723, rowFin 138724, rowFin 138725, rowFin 138726, rowFin 138727]

def part008 : List (Fin 149155) := [rowFin 138728, rowFin 138729, rowFin 138730, rowFin 138731, rowFin 138732, rowFin 138733, rowFin 138734, rowFin 138735, rowFin 138736, rowFin 138737]

def part009 : List (Fin 149155) := [rowFin 138738, rowFin 138739, rowFin 138740, rowFin 138741, rowFin 138742, rowFin 138743, rowFin 138744, rowFin 138745, rowFin 138746, rowFin 138747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138648.done (And.intro Row138649.done (And.intro Row138650.done (And.intro Row138651.done (And.intro Row138652.done (And.intro Row138653.done (And.intro Row138654.done (And.intro Row138655.done (And.intro Row138656.done (Row138657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138658.done (And.intro Row138659.done (And.intro Row138660.done (And.intro Row138661.done (And.intro Row138662.done (And.intro Row138663.done (And.intro Row138664.done (And.intro Row138665.done (And.intro Row138666.done (Row138667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138668.done (And.intro Row138669.done (And.intro Row138670.done (And.intro Row138671.done (And.intro Row138672.done (And.intro Row138673.done (And.intro Row138674.done (And.intro Row138675.done (And.intro Row138676.done (Row138677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138678.done (And.intro Row138679.done (And.intro Row138680.done (And.intro Row138681.done (And.intro Row138682.done (And.intro Row138683.done (And.intro Row138684.done (And.intro Row138685.done (And.intro Row138686.done (Row138687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138688.done (And.intro Row138689.done (And.intro Row138690.done (And.intro Row138691.done (And.intro Row138692.done (And.intro Row138693.done (And.intro Row138694.done (And.intro Row138695.done (And.intro Row138696.done (Row138697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138698.done (And.intro Row138699.done (And.intro Row138700.done (And.intro Row138701.done (And.intro Row138702.done (And.intro Row138703.done (And.intro Row138704.done (And.intro Row138705.done (And.intro Row138706.done (Row138707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138708.done (And.intro Row138709.done (And.intro Row138710.done (And.intro Row138711.done (And.intro Row138712.done (And.intro Row138713.done (And.intro Row138714.done (And.intro Row138715.done (And.intro Row138716.done (Row138717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138718.done (And.intro Row138719.done (And.intro Row138720.done (And.intro Row138721.done (And.intro Row138722.done (And.intro Row138723.done (And.intro Row138724.done (And.intro Row138725.done (And.intro Row138726.done (Row138727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138728.done (And.intro Row138729.done (And.intro Row138730.done (And.intro Row138731.done (And.intro Row138732.done (And.intro Row138733.done (And.intro Row138734.done (And.intro Row138735.done (And.intro Row138736.done (Row138737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138738.done (And.intro Row138739.done (And.intro Row138740.done (And.intro Row138741.done (And.intro Row138742.done (And.intro Row138743.done (And.intro Row138744.done (And.intro Row138745.done (And.intro Row138746.done (Row138747.done)))))))))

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
end Elkies28.ScalarShards.G051
