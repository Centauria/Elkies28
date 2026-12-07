import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z041

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G149
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem443 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C443.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem444 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C444.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))

private lemma mem445 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C445.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))

private lemma mem446 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C446.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N055.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))

namespace Row148448
local instance : Fact (Nat.Prime 1143577) := ⟨Elkies28.K28Z041.datum280.prime⟩
noncomputable def split : SplitData 1143577 where
  t0 := Elkies28.K28Z041.datum280.translatedRoot
  t1 := Elkies28.K28Z041.datum281.translatedRoot
  t2 := Elkies28.K28Z041.datum282.translatedRoot
  exponent := Elkies28.K28Z041.datum280.exponent
  root0 := Elkies28.K28Z041.datum280.root
  root1 := Elkies28.K28Z041.datum281.root
  root2 := Elkies28.K28Z041.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88697, by decide⟩ ⟨88698, by decide⟩ ⟨88699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148448) = [(88697, 2), (88698, 2), (88699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum280 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum281 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum282 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum280 (mem443 Elkies28.K28Z041.datum280 hm0) ⟨88697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum281 (mem443 Elkies28.K28Z041.datum281 hm1) ⟨88698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum282 (mem443 Elkies28.K28Z041.datum282 hm2) ⟨88699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148448

namespace Row148449
local instance : Fact (Nat.Prime 1143587) := ⟨Elkies28.K28Z041.datum283.prime⟩
noncomputable def split : SplitData 1143587 where
  t0 := Elkies28.K28Z041.datum283.translatedRoot
  t1 := Elkies28.K28Z041.datum284.translatedRoot
  t2 := Elkies28.K28Z041.datum285.translatedRoot
  exponent := Elkies28.K28Z041.datum283.exponent
  root0 := Elkies28.K28Z041.datum283.root
  root1 := Elkies28.K28Z041.datum284.root
  root2 := Elkies28.K28Z041.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88700, by decide⟩ ⟨88701, by decide⟩ ⟨88702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148449) = [(88700, 2), (88701, 2), (88702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum283 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum284 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum285 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum283 (mem443 Elkies28.K28Z041.datum283 hm0) ⟨88700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum284 (mem443 Elkies28.K28Z041.datum284 hm1) ⟨88701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum285 (mem443 Elkies28.K28Z041.datum285 hm2) ⟨88702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148449

namespace Row148450
local instance : Fact (Nat.Prime 1143619) := ⟨Elkies28.K28Z041.datum287.prime⟩
noncomputable def split : SplitData 1143619 where
  t0 := Elkies28.K28Z041.datum287.translatedRoot
  t1 := Elkies28.K28Z041.datum288.translatedRoot
  t2 := Elkies28.K28Z041.datum289.translatedRoot
  exponent := Elkies28.K28Z041.datum287.exponent
  root0 := Elkies28.K28Z041.datum287.root
  root1 := Elkies28.K28Z041.datum288.root
  root2 := Elkies28.K28Z041.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88704, by decide⟩ ⟨88705, by decide⟩ ⟨88706, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148450) = [(88704, 2), (88705, 2), (88706, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum287 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum288 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum289 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum287 (mem443 Elkies28.K28Z041.datum287 hm0) ⟨88704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum288 (mem443 Elkies28.K28Z041.datum288 hm1) ⟨88705, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum289 (mem443 Elkies28.K28Z041.datum289 hm2) ⟨88706, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148450

namespace Row148451
local instance : Fact (Nat.Prime 1143763) := ⟨Elkies28.K28Z041.datum296.prime⟩
noncomputable def split : SplitData 1143763 where
  t0 := Elkies28.K28Z041.datum296.translatedRoot
  t1 := Elkies28.K28Z041.datum297.translatedRoot
  t2 := Elkies28.K28Z041.datum298.translatedRoot
  exponent := Elkies28.K28Z041.datum296.exponent
  root0 := Elkies28.K28Z041.datum296.root
  root1 := Elkies28.K28Z041.datum297.root
  root2 := Elkies28.K28Z041.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88713, by decide⟩ ⟨88714, by decide⟩ ⟨88715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148451) = [(88713, 2), (88714, 2), (88715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum296 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum297 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum298 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum296 (mem443 Elkies28.K28Z041.datum296 hm0) ⟨88713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum297 (mem443 Elkies28.K28Z041.datum297 hm1) ⟨88714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum298 (mem443 Elkies28.K28Z041.datum298 hm2) ⟨88715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148451

namespace Row148452
local instance : Fact (Nat.Prime 1143893) := ⟨Elkies28.K28Z041.datum305.prime⟩
noncomputable def split : SplitData 1143893 where
  t0 := Elkies28.K28Z041.datum305.translatedRoot
  t1 := Elkies28.K28Z041.datum306.translatedRoot
  t2 := Elkies28.K28Z041.datum307.translatedRoot
  exponent := Elkies28.K28Z041.datum305.exponent
  root0 := Elkies28.K28Z041.datum305.root
  root1 := Elkies28.K28Z041.datum306.root
  root2 := Elkies28.K28Z041.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88722, by decide⟩ ⟨88723, by decide⟩ ⟨88724, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148452) = [(88722, 2), (88723, 2), (88724, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum305 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum306 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum307 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum305 (mem443 Elkies28.K28Z041.datum305 hm0) ⟨88722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum306 (mem443 Elkies28.K28Z041.datum306 hm1) ⟨88723, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum307 (mem443 Elkies28.K28Z041.datum307 hm2) ⟨88724, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148452

namespace Row148453
local instance : Fact (Nat.Prime 1143977) := ⟨Elkies28.K28Z041.datum309.prime⟩
noncomputable def split : SplitData 1143977 where
  t0 := Elkies28.K28Z041.datum309.translatedRoot
  t1 := Elkies28.K28Z041.datum310.translatedRoot
  t2 := Elkies28.K28Z041.datum311.translatedRoot
  exponent := Elkies28.K28Z041.datum309.exponent
  root0 := Elkies28.K28Z041.datum309.root
  root1 := Elkies28.K28Z041.datum310.root
  root2 := Elkies28.K28Z041.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88726, by decide⟩ ⟨88727, by decide⟩ ⟨88728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148453) = [(88726, 2), (88727, 2), (88728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum309 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum310 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum311 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum309 (mem443 Elkies28.K28Z041.datum309 hm0) ⟨88726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum310 (mem443 Elkies28.K28Z041.datum310 hm1) ⟨88727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum311 (mem443 Elkies28.K28Z041.datum311 hm2) ⟨88728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148453

namespace Row148454
local instance : Fact (Nat.Prime 1144103) := ⟨Elkies28.K28Z041.datum315.prime⟩
noncomputable def split : SplitData 1144103 where
  t0 := Elkies28.K28Z041.datum315.translatedRoot
  t1 := Elkies28.K28Z041.datum316.translatedRoot
  t2 := Elkies28.K28Z041.datum317.translatedRoot
  exponent := Elkies28.K28Z041.datum315.exponent
  root0 := Elkies28.K28Z041.datum315.root
  root1 := Elkies28.K28Z041.datum316.root
  root2 := Elkies28.K28Z041.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88732, by decide⟩ ⟨88733, by decide⟩ ⟨88734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148454) = [(88732, 2), (88733, 2), (88734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum315 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum316 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum317 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum315 (mem443 Elkies28.K28Z041.datum315 hm0) ⟨88732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum316 (mem443 Elkies28.K28Z041.datum316 hm1) ⟨88733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum317 (mem443 Elkies28.K28Z041.datum317 hm2) ⟨88734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148454

namespace Row148455
local instance : Fact (Nat.Prime 1144163) := ⟨Elkies28.K28Z041.datum321.prime⟩
noncomputable def split : SplitData 1144163 where
  t0 := Elkies28.K28Z041.datum321.translatedRoot
  t1 := Elkies28.K28Z041.datum322.translatedRoot
  t2 := Elkies28.K28Z041.datum323.translatedRoot
  exponent := Elkies28.K28Z041.datum321.exponent
  root0 := Elkies28.K28Z041.datum321.root
  root1 := Elkies28.K28Z041.datum322.root
  root2 := Elkies28.K28Z041.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88738, by decide⟩ ⟨88739, by decide⟩ ⟨88740, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148455) = [(88738, 2), (88739, 2), (88740, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum321 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum322 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum323 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum321 (mem443 Elkies28.K28Z041.datum321 hm0) ⟨88738, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum322 (mem443 Elkies28.K28Z041.datum322 hm1) ⟨88739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum323 (mem443 Elkies28.K28Z041.datum323 hm2) ⟨88740, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148455

namespace Row148456
local instance : Fact (Nat.Prime 1144223) := ⟨Elkies28.K28Z041.datum324.prime⟩
noncomputable def split : SplitData 1144223 where
  t0 := Elkies28.K28Z041.datum324.translatedRoot
  t1 := Elkies28.K28Z041.datum325.translatedRoot
  t2 := Elkies28.K28Z041.datum326.translatedRoot
  exponent := Elkies28.K28Z041.datum324.exponent
  root0 := Elkies28.K28Z041.datum324.root
  root1 := Elkies28.K28Z041.datum325.root
  root2 := Elkies28.K28Z041.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88741, by decide⟩ ⟨88742, by decide⟩ ⟨88743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148456) = [(88741, 2), (88742, 2), (88743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum324 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum325 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum326 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum324 (mem443 Elkies28.K28Z041.datum324 hm0) ⟨88741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum325 (mem443 Elkies28.K28Z041.datum325 hm1) ⟨88742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum326 (mem443 Elkies28.K28Z041.datum326 hm2) ⟨88743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148456

namespace Row148457
local instance : Fact (Nat.Prime 1144393) := ⟨Elkies28.K28Z041.datum332.prime⟩
noncomputable def split : SplitData 1144393 where
  t0 := Elkies28.K28Z041.datum332.translatedRoot
  t1 := Elkies28.K28Z041.datum333.translatedRoot
  t2 := Elkies28.K28Z041.datum334.translatedRoot
  exponent := Elkies28.K28Z041.datum332.exponent
  root0 := Elkies28.K28Z041.datum332.root
  root1 := Elkies28.K28Z041.datum333.root
  root2 := Elkies28.K28Z041.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88749, by decide⟩ ⟨88750, by decide⟩ ⟨88751, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148457) = [(88749, 2), (88750, 2), (88751, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum332 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum333 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum334 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum332 (mem443 Elkies28.K28Z041.datum332 hm0) ⟨88749, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum333 (mem443 Elkies28.K28Z041.datum333 hm1) ⟨88750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum334 (mem443 Elkies28.K28Z041.datum334 hm2) ⟨88751, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148457

namespace Row148458
local instance : Fact (Nat.Prime 1144417) := ⟨Elkies28.K28Z041.datum336.prime⟩
noncomputable def split : SplitData 1144417 where
  t0 := Elkies28.K28Z041.datum336.translatedRoot
  t1 := Elkies28.K28Z041.datum337.translatedRoot
  t2 := Elkies28.K28Z041.datum338.translatedRoot
  exponent := Elkies28.K28Z041.datum336.exponent
  root0 := Elkies28.K28Z041.datum336.root
  root1 := Elkies28.K28Z041.datum337.root
  root2 := Elkies28.K28Z041.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88753, by decide⟩ ⟨88754, by decide⟩ ⟨88755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148458) = [(88753, 2), (88754, 2), (88755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum336 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum337 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum338 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum336 (mem443 Elkies28.K28Z041.datum336 hm0) ⟨88753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum337 (mem443 Elkies28.K28Z041.datum337 hm1) ⟨88754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum338 (mem443 Elkies28.K28Z041.datum338 hm2) ⟨88755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148458

namespace Row148459
local instance : Fact (Nat.Prime 1144483) := ⟨Elkies28.K28Z041.datum342.prime⟩
noncomputable def split : SplitData 1144483 where
  t0 := Elkies28.K28Z041.datum342.translatedRoot
  t1 := Elkies28.K28Z041.datum343.translatedRoot
  t2 := Elkies28.K28Z041.datum344.translatedRoot
  exponent := Elkies28.K28Z041.datum342.exponent
  root0 := Elkies28.K28Z041.datum342.root
  root1 := Elkies28.K28Z041.datum343.root
  root2 := Elkies28.K28Z041.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88759, by decide⟩ ⟨88760, by decide⟩ ⟨88761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148459) = [(88759, 2), (88760, 2), (88761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum342 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum343 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum344 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum342 (mem443 Elkies28.K28Z041.datum342 hm0) ⟨88759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum343 (mem443 Elkies28.K28Z041.datum343 hm1) ⟨88760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum344 (mem443 Elkies28.K28Z041.datum344 hm2) ⟨88761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148459

namespace Row148460
local instance : Fact (Nat.Prime 1144523) := ⟨Elkies28.K28Z041.datum347.prime⟩
noncomputable def split : SplitData 1144523 where
  t0 := Elkies28.K28Z041.datum347.translatedRoot
  t1 := Elkies28.K28Z041.datum348.translatedRoot
  t2 := Elkies28.K28Z041.datum349.translatedRoot
  exponent := Elkies28.K28Z041.datum347.exponent
  root0 := Elkies28.K28Z041.datum347.root
  root1 := Elkies28.K28Z041.datum348.root
  root2 := Elkies28.K28Z041.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88764, by decide⟩ ⟨88765, by decide⟩ ⟨88766, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148460) = [(88764, 2), (88765, 2), (88766, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum347 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum348 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum349 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum347 (mem443 Elkies28.K28Z041.datum347 hm0) ⟨88764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum348 (mem443 Elkies28.K28Z041.datum348 hm1) ⟨88765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum349 (mem443 Elkies28.K28Z041.datum349 hm2) ⟨88766, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148460

namespace Row148461
local instance : Fact (Nat.Prime 1144657) := ⟨Elkies28.K28Z041.datum356.prime⟩
noncomputable def split : SplitData 1144657 where
  t0 := Elkies28.K28Z041.datum356.translatedRoot
  t1 := Elkies28.K28Z041.datum357.translatedRoot
  t2 := Elkies28.K28Z041.datum358.translatedRoot
  exponent := Elkies28.K28Z041.datum356.exponent
  root0 := Elkies28.K28Z041.datum356.root
  root1 := Elkies28.K28Z041.datum357.root
  root2 := Elkies28.K28Z041.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88773, by decide⟩ ⟨88774, by decide⟩ ⟨88775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148461) = [(88773, 2), (88774, 2), (88775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum356 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum357 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum358 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum356 (mem443 Elkies28.K28Z041.datum356 hm0) ⟨88773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum357 (mem443 Elkies28.K28Z041.datum357 hm1) ⟨88774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum358 (mem443 Elkies28.K28Z041.datum358 hm2) ⟨88775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148461

namespace Row148462
local instance : Fact (Nat.Prime 1144667) := ⟨Elkies28.K28Z041.datum359.prime⟩
noncomputable def split : SplitData 1144667 where
  t0 := Elkies28.K28Z041.datum359.translatedRoot
  t1 := Elkies28.K28Z041.datum360.translatedRoot
  t2 := Elkies28.K28Z041.datum361.translatedRoot
  exponent := Elkies28.K28Z041.datum359.exponent
  root0 := Elkies28.K28Z041.datum359.root
  root1 := Elkies28.K28Z041.datum360.root
  root2 := Elkies28.K28Z041.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88776, by decide⟩ ⟨88777, by decide⟩ ⟨88778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148462) = [(88776, 2), (88777, 2), (88778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum359 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum360 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum361 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum359 (mem443 Elkies28.K28Z041.datum359 hm0) ⟨88776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum360 (mem443 Elkies28.K28Z041.datum360 hm1) ⟨88777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum361 (mem443 Elkies28.K28Z041.datum361 hm2) ⟨88778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148462

namespace Row148463
local instance : Fact (Nat.Prime 1144739) := ⟨Elkies28.K28Z041.datum365.prime⟩
noncomputable def split : SplitData 1144739 where
  t0 := Elkies28.K28Z041.datum365.translatedRoot
  t1 := Elkies28.K28Z041.datum366.translatedRoot
  t2 := Elkies28.K28Z041.datum367.translatedRoot
  exponent := Elkies28.K28Z041.datum365.exponent
  root0 := Elkies28.K28Z041.datum365.root
  root1 := Elkies28.K28Z041.datum366.root
  root2 := Elkies28.K28Z041.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88782, by decide⟩ ⟨88783, by decide⟩ ⟨88784, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148463) = [(88782, 2), (88783, 2), (88784, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum365 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum366 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum367 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum365 (mem443 Elkies28.K28Z041.datum365 hm0) ⟨88782, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum366 (mem443 Elkies28.K28Z041.datum366 hm1) ⟨88783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum367 (mem443 Elkies28.K28Z041.datum367 hm2) ⟨88784, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148463

namespace Row148464
local instance : Fact (Nat.Prime 1144877) := ⟨Elkies28.K28Z041.datum370.prime⟩
noncomputable def split : SplitData 1144877 where
  t0 := Elkies28.K28Z041.datum370.translatedRoot
  t1 := Elkies28.K28Z041.datum371.translatedRoot
  t2 := Elkies28.K28Z041.datum372.translatedRoot
  exponent := Elkies28.K28Z041.datum370.exponent
  root0 := Elkies28.K28Z041.datum370.root
  root1 := Elkies28.K28Z041.datum371.root
  root2 := Elkies28.K28Z041.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88787, by decide⟩ ⟨88788, by decide⟩ ⟨88789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148464) = [(88787, 2), (88788, 2), (88789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum370 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum371 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum372 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum370 (mem443 Elkies28.K28Z041.datum370 hm0) ⟨88787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum371 (mem443 Elkies28.K28Z041.datum371 hm1) ⟨88788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum372 (mem443 Elkies28.K28Z041.datum372 hm2) ⟨88789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148464

namespace Row148465
local instance : Fact (Nat.Prime 1144901) := ⟨Elkies28.K28Z041.datum375.prime⟩
noncomputable def split : SplitData 1144901 where
  t0 := Elkies28.K28Z041.datum375.translatedRoot
  t1 := Elkies28.K28Z041.datum376.translatedRoot
  t2 := Elkies28.K28Z041.datum377.translatedRoot
  exponent := Elkies28.K28Z041.datum375.exponent
  root0 := Elkies28.K28Z041.datum375.root
  root1 := Elkies28.K28Z041.datum376.root
  root2 := Elkies28.K28Z041.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88792, by decide⟩ ⟨88793, by decide⟩ ⟨88794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148465) = [(88792, 2), (88793, 2), (88794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum375 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum376 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum377 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum375 (mem443 Elkies28.K28Z041.datum375 hm0) ⟨88792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum376 (mem443 Elkies28.K28Z041.datum376 hm1) ⟨88793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum377 (mem443 Elkies28.K28Z041.datum377 hm2) ⟨88794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148465

namespace Row148466
local instance : Fact (Nat.Prime 1144907) := ⟨Elkies28.K28Z041.datum379.prime⟩
noncomputable def split : SplitData 1144907 where
  t0 := Elkies28.K28Z041.datum379.translatedRoot
  t1 := Elkies28.K28Z041.datum380.translatedRoot
  t2 := Elkies28.K28Z041.datum381.translatedRoot
  exponent := Elkies28.K28Z041.datum379.exponent
  root0 := Elkies28.K28Z041.datum379.root
  root1 := Elkies28.K28Z041.datum380.root
  root2 := Elkies28.K28Z041.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88796, by decide⟩ ⟨88797, by decide⟩ ⟨88798, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148466) = [(88796, 2), (88797, 2), (88798, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum379 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum380 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum381 ∈ Elkies28.K28C443.rawData := by simp [Elkies28.K28C443.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum379 (mem443 Elkies28.K28Z041.datum379 hm0) ⟨88796, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum380 (mem443 Elkies28.K28Z041.datum380 hm1) ⟨88797, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum381 (mem443 Elkies28.K28Z041.datum381 hm2) ⟨88798, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148466

namespace Row148467
local instance : Fact (Nat.Prime 1145059) := ⟨Elkies28.K28Z041.datum388.prime⟩
noncomputable def split : SplitData 1145059 where
  t0 := Elkies28.K28Z041.datum388.translatedRoot
  t1 := Elkies28.K28Z041.datum389.translatedRoot
  t2 := Elkies28.K28Z041.datum390.translatedRoot
  exponent := Elkies28.K28Z041.datum388.exponent
  root0 := Elkies28.K28Z041.datum388.root
  root1 := Elkies28.K28Z041.datum389.root
  root2 := Elkies28.K28Z041.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88805, by decide⟩ ⟨88806, by decide⟩ ⟨88807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148467) = [(88805, 2), (88806, 2), (88807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum388 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum389 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum390 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum388 (mem444 Elkies28.K28Z041.datum388 hm0) ⟨88805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum389 (mem444 Elkies28.K28Z041.datum389 hm1) ⟨88806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum390 (mem444 Elkies28.K28Z041.datum390 hm2) ⟨88807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148467

namespace Row148468
local instance : Fact (Nat.Prime 1145143) := ⟨Elkies28.K28Z041.datum393.prime⟩
noncomputable def split : SplitData 1145143 where
  t0 := Elkies28.K28Z041.datum393.translatedRoot
  t1 := Elkies28.K28Z041.datum394.translatedRoot
  t2 := Elkies28.K28Z041.datum395.translatedRoot
  exponent := Elkies28.K28Z041.datum393.exponent
  root0 := Elkies28.K28Z041.datum393.root
  root1 := Elkies28.K28Z041.datum394.root
  root2 := Elkies28.K28Z041.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88810, by decide⟩ ⟨88811, by decide⟩ ⟨88812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148468) = [(88810, 2), (88811, 2), (88812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum393 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum394 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum395 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum393 (mem444 Elkies28.K28Z041.datum393 hm0) ⟨88810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum394 (mem444 Elkies28.K28Z041.datum394 hm1) ⟨88811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum395 (mem444 Elkies28.K28Z041.datum395 hm2) ⟨88812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148468

namespace Row148469
local instance : Fact (Nat.Prime 1145203) := ⟨Elkies28.K28Z041.datum398.prime⟩
noncomputable def split : SplitData 1145203 where
  t0 := Elkies28.K28Z041.datum398.translatedRoot
  t1 := Elkies28.K28Z041.datum399.translatedRoot
  t2 := Elkies28.K28Z041.datum400.translatedRoot
  exponent := Elkies28.K28Z041.datum398.exponent
  root0 := Elkies28.K28Z041.datum398.root
  root1 := Elkies28.K28Z041.datum399.root
  root2 := Elkies28.K28Z041.datum400.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88815, by decide⟩ ⟨88816, by decide⟩ ⟨88817, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148469) = [(88815, 2), (88816, 2), (88817, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum398 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum399 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum400 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum398 (mem444 Elkies28.K28Z041.datum398 hm0) ⟨88815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum399 (mem444 Elkies28.K28Z041.datum399 hm1) ⟨88816, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum400 (mem444 Elkies28.K28Z041.datum400 hm2) ⟨88817, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148469

namespace Row148470
local instance : Fact (Nat.Prime 1145281) := ⟨Elkies28.K28Z041.datum403.prime⟩
noncomputable def split : SplitData 1145281 where
  t0 := Elkies28.K28Z041.datum403.translatedRoot
  t1 := Elkies28.K28Z041.datum404.translatedRoot
  t2 := Elkies28.K28Z041.datum405.translatedRoot
  exponent := Elkies28.K28Z041.datum403.exponent
  root0 := Elkies28.K28Z041.datum403.root
  root1 := Elkies28.K28Z041.datum404.root
  root2 := Elkies28.K28Z041.datum405.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88820, by decide⟩ ⟨88821, by decide⟩ ⟨88822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148470) = [(88820, 2), (88821, 2), (88822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum403 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum404 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum405 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum403 (mem444 Elkies28.K28Z041.datum403 hm0) ⟨88820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum404 (mem444 Elkies28.K28Z041.datum404 hm1) ⟨88821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum405 (mem444 Elkies28.K28Z041.datum405 hm2) ⟨88822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148470

namespace Row148471
local instance : Fact (Nat.Prime 1145299) := ⟨Elkies28.K28Z041.datum407.prime⟩
noncomputable def split : SplitData 1145299 where
  t0 := Elkies28.K28Z041.datum407.translatedRoot
  t1 := Elkies28.K28Z041.datum408.translatedRoot
  t2 := Elkies28.K28Z041.datum409.translatedRoot
  exponent := Elkies28.K28Z041.datum407.exponent
  root0 := Elkies28.K28Z041.datum407.root
  root1 := Elkies28.K28Z041.datum408.root
  root2 := Elkies28.K28Z041.datum409.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88824, by decide⟩ ⟨88825, by decide⟩ ⟨88826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148471) = [(88824, 2), (88825, 2), (88826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum407 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum408 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum409 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum407 (mem444 Elkies28.K28Z041.datum407 hm0) ⟨88824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum408 (mem444 Elkies28.K28Z041.datum408 hm1) ⟨88825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum409 (mem444 Elkies28.K28Z041.datum409 hm2) ⟨88826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148471

namespace Row148472
local instance : Fact (Nat.Prime 1145311) := ⟨Elkies28.K28Z041.datum410.prime⟩
noncomputable def split : SplitData 1145311 where
  t0 := Elkies28.K28Z041.datum410.translatedRoot
  t1 := Elkies28.K28Z041.datum411.translatedRoot
  t2 := Elkies28.K28Z041.datum412.translatedRoot
  exponent := Elkies28.K28Z041.datum410.exponent
  root0 := Elkies28.K28Z041.datum410.root
  root1 := Elkies28.K28Z041.datum411.root
  root2 := Elkies28.K28Z041.datum412.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88827, by decide⟩ ⟨88828, by decide⟩ ⟨88829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148472) = [(88827, 2), (88828, 2), (88829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum410 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum411 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum412 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum410 (mem444 Elkies28.K28Z041.datum410 hm0) ⟨88827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum411 (mem444 Elkies28.K28Z041.datum411 hm1) ⟨88828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum412 (mem444 Elkies28.K28Z041.datum412 hm2) ⟨88829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148472

namespace Row148473
local instance : Fact (Nat.Prime 1145369) := ⟨Elkies28.K28Z041.datum415.prime⟩
noncomputable def split : SplitData 1145369 where
  t0 := Elkies28.K28Z041.datum415.translatedRoot
  t1 := Elkies28.K28Z041.datum416.translatedRoot
  t2 := Elkies28.K28Z041.datum417.translatedRoot
  exponent := Elkies28.K28Z041.datum415.exponent
  root0 := Elkies28.K28Z041.datum415.root
  root1 := Elkies28.K28Z041.datum416.root
  root2 := Elkies28.K28Z041.datum417.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88832, by decide⟩ ⟨88833, by decide⟩ ⟨88834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148473) = [(88832, 2), (88833, 2), (88834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum415 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum416 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum417 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum415 (mem444 Elkies28.K28Z041.datum415 hm0) ⟨88832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum416 (mem444 Elkies28.K28Z041.datum416 hm1) ⟨88833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum417 (mem444 Elkies28.K28Z041.datum417 hm2) ⟨88834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148473

namespace Row148474
local instance : Fact (Nat.Prime 1145381) := ⟨Elkies28.K28Z041.datum419.prime⟩
noncomputable def split : SplitData 1145381 where
  t0 := Elkies28.K28Z041.datum419.translatedRoot
  t1 := Elkies28.K28Z041.datum420.translatedRoot
  t2 := Elkies28.K28Z041.datum421.translatedRoot
  exponent := Elkies28.K28Z041.datum419.exponent
  root0 := Elkies28.K28Z041.datum419.root
  root1 := Elkies28.K28Z041.datum420.root
  root2 := Elkies28.K28Z041.datum421.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88836, by decide⟩ ⟨88837, by decide⟩ ⟨88838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148474) = [(88836, 2), (88837, 2), (88838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum419 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum420 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum421 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum419 (mem444 Elkies28.K28Z041.datum419 hm0) ⟨88836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum420 (mem444 Elkies28.K28Z041.datum420 hm1) ⟨88837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum421 (mem444 Elkies28.K28Z041.datum421 hm2) ⟨88838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148474

namespace Row148475
local instance : Fact (Nat.Prime 1145393) := ⟨Elkies28.K28Z041.datum423.prime⟩
noncomputable def split : SplitData 1145393 where
  t0 := Elkies28.K28Z041.datum423.translatedRoot
  t1 := Elkies28.K28Z041.datum424.translatedRoot
  t2 := Elkies28.K28Z041.datum425.translatedRoot
  exponent := Elkies28.K28Z041.datum423.exponent
  root0 := Elkies28.K28Z041.datum423.root
  root1 := Elkies28.K28Z041.datum424.root
  root2 := Elkies28.K28Z041.datum425.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88840, by decide⟩ ⟨88841, by decide⟩ ⟨88842, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148475) = [(88840, 2), (88841, 2), (88842, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum423 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum424 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum425 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum423 (mem444 Elkies28.K28Z041.datum423 hm0) ⟨88840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum424 (mem444 Elkies28.K28Z041.datum424 hm1) ⟨88841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum425 (mem444 Elkies28.K28Z041.datum425 hm2) ⟨88842, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148475

namespace Row148476
local instance : Fact (Nat.Prime 1145479) := ⟨Elkies28.K28Z041.datum428.prime⟩
noncomputable def split : SplitData 1145479 where
  t0 := Elkies28.K28Z041.datum428.translatedRoot
  t1 := Elkies28.K28Z041.datum429.translatedRoot
  t2 := Elkies28.K28Z041.datum430.translatedRoot
  exponent := Elkies28.K28Z041.datum428.exponent
  root0 := Elkies28.K28Z041.datum428.root
  root1 := Elkies28.K28Z041.datum429.root
  root2 := Elkies28.K28Z041.datum430.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88845, by decide⟩ ⟨88846, by decide⟩ ⟨88847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148476) = [(88845, 2), (88846, 2), (88847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum428 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum429 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum430 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum428 (mem444 Elkies28.K28Z041.datum428 hm0) ⟨88845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum429 (mem444 Elkies28.K28Z041.datum429 hm1) ⟨88846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum430 (mem444 Elkies28.K28Z041.datum430 hm2) ⟨88847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148476

namespace Row148477
local instance : Fact (Nat.Prime 1145611) := ⟨Elkies28.K28Z041.datum435.prime⟩
noncomputable def split : SplitData 1145611 where
  t0 := Elkies28.K28Z041.datum435.translatedRoot
  t1 := Elkies28.K28Z041.datum436.translatedRoot
  t2 := Elkies28.K28Z041.datum437.translatedRoot
  exponent := Elkies28.K28Z041.datum435.exponent
  root0 := Elkies28.K28Z041.datum435.root
  root1 := Elkies28.K28Z041.datum436.root
  root2 := Elkies28.K28Z041.datum437.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88852, by decide⟩ ⟨88853, by decide⟩ ⟨88854, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148477) = [(88852, 2), (88853, 2), (88854, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum435 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum436 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum437 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum435 (mem444 Elkies28.K28Z041.datum435 hm0) ⟨88852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum436 (mem444 Elkies28.K28Z041.datum436 hm1) ⟨88853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum437 (mem444 Elkies28.K28Z041.datum437 hm2) ⟨88854, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148477

namespace Row148478
local instance : Fact (Nat.Prime 1145623) := ⟨Elkies28.K28Z041.datum439.prime⟩
noncomputable def split : SplitData 1145623 where
  t0 := Elkies28.K28Z041.datum439.translatedRoot
  t1 := Elkies28.K28Z041.datum440.translatedRoot
  t2 := Elkies28.K28Z041.datum441.translatedRoot
  exponent := Elkies28.K28Z041.datum439.exponent
  root0 := Elkies28.K28Z041.datum439.root
  root1 := Elkies28.K28Z041.datum440.root
  root2 := Elkies28.K28Z041.datum441.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88856, by decide⟩ ⟨88857, by decide⟩ ⟨88858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148478) = [(88856, 2), (88857, 2), (88858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum439 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum440 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum441 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum439 (mem444 Elkies28.K28Z041.datum439 hm0) ⟨88856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum440 (mem444 Elkies28.K28Z041.datum440 hm1) ⟨88857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum441 (mem444 Elkies28.K28Z041.datum441 hm2) ⟨88858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148478

namespace Row148479
local instance : Fact (Nat.Prime 1145743) := ⟨Elkies28.K28Z041.datum445.prime⟩
noncomputable def split : SplitData 1145743 where
  t0 := Elkies28.K28Z041.datum445.translatedRoot
  t1 := Elkies28.K28Z041.datum446.translatedRoot
  t2 := Elkies28.K28Z041.datum447.translatedRoot
  exponent := Elkies28.K28Z041.datum445.exponent
  root0 := Elkies28.K28Z041.datum445.root
  root1 := Elkies28.K28Z041.datum446.root
  root2 := Elkies28.K28Z041.datum447.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88862, by decide⟩ ⟨88863, by decide⟩ ⟨88864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148479) = [(88862, 2), (88863, 2), (88864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum445 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum446 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum447 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum445 (mem444 Elkies28.K28Z041.datum445 hm0) ⟨88862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum446 (mem444 Elkies28.K28Z041.datum446 hm1) ⟨88863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum447 (mem444 Elkies28.K28Z041.datum447 hm2) ⟨88864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148479

namespace Row148480
local instance : Fact (Nat.Prime 1145803) := ⟨Elkies28.K28Z041.datum452.prime⟩
noncomputable def split : SplitData 1145803 where
  t0 := Elkies28.K28Z041.datum452.translatedRoot
  t1 := Elkies28.K28Z041.datum453.translatedRoot
  t2 := Elkies28.K28Z041.datum454.translatedRoot
  exponent := Elkies28.K28Z041.datum452.exponent
  root0 := Elkies28.K28Z041.datum452.root
  root1 := Elkies28.K28Z041.datum453.root
  root2 := Elkies28.K28Z041.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88869, by decide⟩ ⟨88870, by decide⟩ ⟨88871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148480) = [(88869, 2), (88870, 2), (88871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum452 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum453 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum454 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum452 (mem444 Elkies28.K28Z041.datum452 hm0) ⟨88869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum453 (mem444 Elkies28.K28Z041.datum453 hm1) ⟨88870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum454 (mem444 Elkies28.K28Z041.datum454 hm2) ⟨88871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148480

namespace Row148481
local instance : Fact (Nat.Prime 1145899) := ⟨Elkies28.K28Z041.datum459.prime⟩
noncomputable def split : SplitData 1145899 where
  t0 := Elkies28.K28Z041.datum459.translatedRoot
  t1 := Elkies28.K28Z041.datum460.translatedRoot
  t2 := Elkies28.K28Z041.datum461.translatedRoot
  exponent := Elkies28.K28Z041.datum459.exponent
  root0 := Elkies28.K28Z041.datum459.root
  root1 := Elkies28.K28Z041.datum460.root
  root2 := Elkies28.K28Z041.datum461.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88876, by decide⟩ ⟨88877, by decide⟩ ⟨88878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148481) = [(88876, 2), (88877, 2), (88878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum459 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum460 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum461 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum459 (mem444 Elkies28.K28Z041.datum459 hm0) ⟨88876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum460 (mem444 Elkies28.K28Z041.datum460 hm1) ⟨88877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum461 (mem444 Elkies28.K28Z041.datum461 hm2) ⟨88878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148481

namespace Row148482
local instance : Fact (Nat.Prime 1145983) := ⟨Elkies28.K28Z041.datum463.prime⟩
noncomputable def split : SplitData 1145983 where
  t0 := Elkies28.K28Z041.datum463.translatedRoot
  t1 := Elkies28.K28Z041.datum464.translatedRoot
  t2 := Elkies28.K28Z041.datum465.translatedRoot
  exponent := Elkies28.K28Z041.datum463.exponent
  root0 := Elkies28.K28Z041.datum463.root
  root1 := Elkies28.K28Z041.datum464.root
  root2 := Elkies28.K28Z041.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88880, by decide⟩ ⟨88881, by decide⟩ ⟨88882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148482) = [(88880, 2), (88881, 2), (88882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum463 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum464 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum465 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum463 (mem444 Elkies28.K28Z041.datum463 hm0) ⟨88880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum464 (mem444 Elkies28.K28Z041.datum464 hm1) ⟨88881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum465 (mem444 Elkies28.K28Z041.datum465 hm2) ⟨88882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148482

namespace Row148483
local instance : Fact (Nat.Prime 1146071) := ⟨Elkies28.K28Z041.datum469.prime⟩
noncomputable def split : SplitData 1146071 where
  t0 := Elkies28.K28Z041.datum469.translatedRoot
  t1 := Elkies28.K28Z041.datum470.translatedRoot
  t2 := Elkies28.K28Z041.datum471.translatedRoot
  exponent := Elkies28.K28Z041.datum469.exponent
  root0 := Elkies28.K28Z041.datum469.root
  root1 := Elkies28.K28Z041.datum470.root
  root2 := Elkies28.K28Z041.datum471.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88886, by decide⟩ ⟨88887, by decide⟩ ⟨88888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148483) = [(88886, 2), (88887, 2), (88888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum469 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum470 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum471 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum469 (mem444 Elkies28.K28Z041.datum469 hm0) ⟨88886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum470 (mem444 Elkies28.K28Z041.datum470 hm1) ⟨88887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum471 (mem444 Elkies28.K28Z041.datum471 hm2) ⟨88888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148483

namespace Row148484
local instance : Fact (Nat.Prime 1146323) := ⟨Elkies28.K28Z041.datum478.prime⟩
noncomputable def split : SplitData 1146323 where
  t0 := Elkies28.K28Z041.datum478.translatedRoot
  t1 := Elkies28.K28Z041.datum479.translatedRoot
  t2 := Elkies28.K28Z041.datum480.translatedRoot
  exponent := Elkies28.K28Z041.datum478.exponent
  root0 := Elkies28.K28Z041.datum478.root
  root1 := Elkies28.K28Z041.datum479.root
  root2 := Elkies28.K28Z041.datum480.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88895, by decide⟩ ⟨88896, by decide⟩ ⟨88897, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148484) = [(88895, 2), (88896, 2), (88897, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum478 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum479 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum480 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum478 (mem444 Elkies28.K28Z041.datum478 hm0) ⟨88895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum479 (mem444 Elkies28.K28Z041.datum479 hm1) ⟨88896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum480 (mem444 Elkies28.K28Z041.datum480 hm2) ⟨88897, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148484

namespace Row148485
local instance : Fact (Nat.Prime 1146391) := ⟨Elkies28.K28Z041.datum484.prime⟩
noncomputable def split : SplitData 1146391 where
  t0 := Elkies28.K28Z041.datum484.translatedRoot
  t1 := Elkies28.K28Z041.datum485.translatedRoot
  t2 := Elkies28.K28Z041.datum486.translatedRoot
  exponent := Elkies28.K28Z041.datum484.exponent
  root0 := Elkies28.K28Z041.datum484.root
  root1 := Elkies28.K28Z041.datum485.root
  root2 := Elkies28.K28Z041.datum486.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88901, by decide⟩ ⟨88902, by decide⟩ ⟨88903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148485) = [(88901, 2), (88902, 2), (88903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum484 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum485 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum486 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum484 (mem444 Elkies28.K28Z041.datum484 hm0) ⟨88901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum485 (mem444 Elkies28.K28Z041.datum485 hm1) ⟨88902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum486 (mem444 Elkies28.K28Z041.datum486 hm2) ⟨88903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148485

namespace Row148486
local instance : Fact (Nat.Prime 1146413) := ⟨Elkies28.K28Z041.datum488.prime⟩
noncomputable def split : SplitData 1146413 where
  t0 := Elkies28.K28Z041.datum488.translatedRoot
  t1 := Elkies28.K28Z041.datum489.translatedRoot
  t2 := Elkies28.K28Z041.datum490.translatedRoot
  exponent := Elkies28.K28Z041.datum488.exponent
  root0 := Elkies28.K28Z041.datum488.root
  root1 := Elkies28.K28Z041.datum489.root
  root2 := Elkies28.K28Z041.datum490.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88905, by decide⟩ ⟨88906, by decide⟩ ⟨88907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148486) = [(88905, 2), (88906, 2), (88907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum488 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum489 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum490 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum488 (mem444 Elkies28.K28Z041.datum488 hm0) ⟨88905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum489 (mem444 Elkies28.K28Z041.datum489 hm1) ⟨88906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum490 (mem444 Elkies28.K28Z041.datum490 hm2) ⟨88907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148486

namespace Row148487
local instance : Fact (Nat.Prime 1146829) := ⟨Elkies28.K28Z041.datum511.prime⟩
noncomputable def split : SplitData 1146829 where
  t0 := Elkies28.K28Z041.datum511.translatedRoot
  t1 := Elkies28.K28Z041.datum512.translatedRoot
  t2 := Elkies28.K28Z041.datum513.translatedRoot
  exponent := Elkies28.K28Z041.datum511.exponent
  root0 := Elkies28.K28Z041.datum511.root
  root1 := Elkies28.K28Z041.datum512.root
  root2 := Elkies28.K28Z041.datum513.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88928, by decide⟩ ⟨88929, by decide⟩ ⟨88930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148487) = [(88928, 2), (88929, 2), (88930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum511 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum512 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum513 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum511 (mem444 Elkies28.K28Z041.datum511 hm0) ⟨88928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum512 (mem444 Elkies28.K28Z041.datum512 hm1) ⟨88929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum513 (mem444 Elkies28.K28Z041.datum513 hm2) ⟨88930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148487

namespace Row148488
local instance : Fact (Nat.Prime 1146857) := ⟨Elkies28.K28Z041.datum516.prime⟩
noncomputable def split : SplitData 1146857 where
  t0 := Elkies28.K28Z041.datum516.translatedRoot
  t1 := Elkies28.K28Z041.datum517.translatedRoot
  t2 := Elkies28.K28Z041.datum518.translatedRoot
  exponent := Elkies28.K28Z041.datum516.exponent
  root0 := Elkies28.K28Z041.datum516.root
  root1 := Elkies28.K28Z041.datum517.root
  root2 := Elkies28.K28Z041.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88933, by decide⟩ ⟨88934, by decide⟩ ⟨88935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148488) = [(88933, 2), (88934, 2), (88935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum516 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum517 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum518 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum516 (mem444 Elkies28.K28Z041.datum516 hm0) ⟨88933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum517 (mem444 Elkies28.K28Z041.datum517 hm1) ⟨88934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum518 (mem444 Elkies28.K28Z041.datum518 hm2) ⟨88935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148488

namespace Row148489
local instance : Fact (Nat.Prime 1146931) := ⟨Elkies28.K28Z041.datum522.prime⟩
noncomputable def split : SplitData 1146931 where
  t0 := Elkies28.K28Z041.datum522.translatedRoot
  t1 := Elkies28.K28Z041.datum523.translatedRoot
  t2 := Elkies28.K28Z041.datum524.translatedRoot
  exponent := Elkies28.K28Z041.datum522.exponent
  root0 := Elkies28.K28Z041.datum522.root
  root1 := Elkies28.K28Z041.datum523.root
  root2 := Elkies28.K28Z041.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88939, by decide⟩ ⟨88940, by decide⟩ ⟨88941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148489) = [(88939, 2), (88940, 2), (88941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum522 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum523 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum524 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum522 (mem444 Elkies28.K28Z041.datum522 hm0) ⟨88939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum523 (mem444 Elkies28.K28Z041.datum523 hm1) ⟨88940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum524 (mem444 Elkies28.K28Z041.datum524 hm2) ⟨88941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148489

namespace Row148490
local instance : Fact (Nat.Prime 1146947) := ⟨Elkies28.K28Z041.datum525.prime⟩
noncomputable def split : SplitData 1146947 where
  t0 := Elkies28.K28Z041.datum525.translatedRoot
  t1 := Elkies28.K28Z041.datum526.translatedRoot
  t2 := Elkies28.K28Z041.datum527.translatedRoot
  exponent := Elkies28.K28Z041.datum525.exponent
  root0 := Elkies28.K28Z041.datum525.root
  root1 := Elkies28.K28Z041.datum526.root
  root2 := Elkies28.K28Z041.datum527.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88942, by decide⟩ ⟨88943, by decide⟩ ⟨88944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148490) = [(88942, 2), (88943, 2), (88944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum525 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum526 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum527 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum525 (mem444 Elkies28.K28Z041.datum525 hm0) ⟨88942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum526 (mem444 Elkies28.K28Z041.datum526 hm1) ⟨88943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum527 (mem444 Elkies28.K28Z041.datum527 hm2) ⟨88944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148490

namespace Row148491
local instance : Fact (Nat.Prime 1147039) := ⟨Elkies28.K28Z041.datum531.prime⟩
noncomputable def split : SplitData 1147039 where
  t0 := Elkies28.K28Z041.datum531.translatedRoot
  t1 := Elkies28.K28Z041.datum532.translatedRoot
  t2 := Elkies28.K28Z041.datum533.translatedRoot
  exponent := Elkies28.K28Z041.datum531.exponent
  root0 := Elkies28.K28Z041.datum531.root
  root1 := Elkies28.K28Z041.datum532.root
  root2 := Elkies28.K28Z041.datum533.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88948, by decide⟩ ⟨88949, by decide⟩ ⟨88950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148491) = [(88948, 2), (88949, 2), (88950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum531 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum532 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum533 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum531 (mem444 Elkies28.K28Z041.datum531 hm0) ⟨88948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum532 (mem444 Elkies28.K28Z041.datum532 hm1) ⟨88949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum533 (mem444 Elkies28.K28Z041.datum533 hm2) ⟨88950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148491

namespace Row148492
local instance : Fact (Nat.Prime 1147117) := ⟨Elkies28.K28Z041.datum537.prime⟩
noncomputable def split : SplitData 1147117 where
  t0 := Elkies28.K28Z041.datum537.translatedRoot
  t1 := Elkies28.K28Z041.datum538.translatedRoot
  t2 := Elkies28.K28Z041.datum539.translatedRoot
  exponent := Elkies28.K28Z041.datum537.exponent
  root0 := Elkies28.K28Z041.datum537.root
  root1 := Elkies28.K28Z041.datum538.root
  root2 := Elkies28.K28Z041.datum539.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88954, by decide⟩ ⟨88955, by decide⟩ ⟨88956, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148492) = [(88954, 2), (88955, 2), (88956, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum537 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum538 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum539 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum537 (mem444 Elkies28.K28Z041.datum537 hm0) ⟨88954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum538 (mem444 Elkies28.K28Z041.datum538 hm1) ⟨88955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum539 (mem444 Elkies28.K28Z041.datum539 hm2) ⟨88956, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148492

namespace Row148493
local instance : Fact (Nat.Prime 1147169) := ⟨Elkies28.K28Z041.datum542.prime⟩
noncomputable def split : SplitData 1147169 where
  t0 := Elkies28.K28Z041.datum542.translatedRoot
  t1 := Elkies28.K28Z041.datum543.translatedRoot
  t2 := Elkies28.K28Z041.datum544.translatedRoot
  exponent := Elkies28.K28Z041.datum542.exponent
  root0 := Elkies28.K28Z041.datum542.root
  root1 := Elkies28.K28Z041.datum543.root
  root2 := Elkies28.K28Z041.datum544.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88959, by decide⟩ ⟨88960, by decide⟩ ⟨88961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148493) = [(88959, 2), (88960, 2), (88961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum542 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum543 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum544 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum542 (mem444 Elkies28.K28Z041.datum542 hm0) ⟨88959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum543 (mem444 Elkies28.K28Z041.datum543 hm1) ⟨88960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum544 (mem444 Elkies28.K28Z041.datum544 hm2) ⟨88961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148493

namespace Row148494
local instance : Fact (Nat.Prime 1147249) := ⟨Elkies28.K28Z041.datum551.prime⟩
noncomputable def split : SplitData 1147249 where
  t0 := Elkies28.K28Z041.datum551.translatedRoot
  t1 := Elkies28.K28Z041.datum552.translatedRoot
  t2 := Elkies28.K28Z041.datum553.translatedRoot
  exponent := Elkies28.K28Z041.datum551.exponent
  root0 := Elkies28.K28Z041.datum551.root
  root1 := Elkies28.K28Z041.datum552.root
  root2 := Elkies28.K28Z041.datum553.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88968, by decide⟩ ⟨88969, by decide⟩ ⟨88970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148494) = [(88968, 2), (88969, 2), (88970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum551 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum552 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum553 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum551 (mem444 Elkies28.K28Z041.datum551 hm0) ⟨88968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum552 (mem444 Elkies28.K28Z041.datum552 hm1) ⟨88969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum553 (mem444 Elkies28.K28Z041.datum553 hm2) ⟨88970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148494

namespace Row148495
local instance : Fact (Nat.Prime 1147301) := ⟨Elkies28.K28Z041.datum556.prime⟩
noncomputable def split : SplitData 1147301 where
  t0 := Elkies28.K28Z041.datum556.translatedRoot
  t1 := Elkies28.K28Z041.datum557.translatedRoot
  t2 := Elkies28.K28Z041.datum558.translatedRoot
  exponent := Elkies28.K28Z041.datum556.exponent
  root0 := Elkies28.K28Z041.datum556.root
  root1 := Elkies28.K28Z041.datum557.root
  root2 := Elkies28.K28Z041.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88973, by decide⟩ ⟨88974, by decide⟩ ⟨88975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148495) = [(88973, 2), (88974, 2), (88975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum556 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum557 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum558 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum556 (mem444 Elkies28.K28Z041.datum556 hm0) ⟨88973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum557 (mem444 Elkies28.K28Z041.datum557 hm1) ⟨88974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum558 (mem444 Elkies28.K28Z041.datum558 hm2) ⟨88975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148495

namespace Row148496
local instance : Fact (Nat.Prime 1147339) := ⟨Elkies28.K28Z041.datum559.prime⟩
noncomputable def split : SplitData 1147339 where
  t0 := Elkies28.K28Z041.datum559.translatedRoot
  t1 := Elkies28.K28Z041.datum560.translatedRoot
  t2 := Elkies28.K28Z041.datum561.translatedRoot
  exponent := Elkies28.K28Z041.datum559.exponent
  root0 := Elkies28.K28Z041.datum559.root
  root1 := Elkies28.K28Z041.datum560.root
  root2 := Elkies28.K28Z041.datum561.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88976, by decide⟩ ⟨88977, by decide⟩ ⟨88978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148496) = [(88976, 2), (88977, 2), (88978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum559 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum560 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum561 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum559 (mem444 Elkies28.K28Z041.datum559 hm0) ⟨88976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum560 (mem444 Elkies28.K28Z041.datum560 hm1) ⟨88977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum561 (mem444 Elkies28.K28Z041.datum561 hm2) ⟨88978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148496

namespace Row148497
local instance : Fact (Nat.Prime 1147351) := ⟨Elkies28.K28Z041.datum562.prime⟩
noncomputable def split : SplitData 1147351 where
  t0 := Elkies28.K28Z041.datum562.translatedRoot
  t1 := Elkies28.K28Z041.datum563.translatedRoot
  t2 := Elkies28.K28Z041.datum564.translatedRoot
  exponent := Elkies28.K28Z041.datum562.exponent
  root0 := Elkies28.K28Z041.datum562.root
  root1 := Elkies28.K28Z041.datum563.root
  root2 := Elkies28.K28Z041.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88979, by decide⟩ ⟨88980, by decide⟩ ⟨88981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148497) = [(88979, 2), (88980, 2), (88981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum562 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum563 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum564 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum562 (mem444 Elkies28.K28Z041.datum562 hm0) ⟨88979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum563 (mem444 Elkies28.K28Z041.datum563 hm1) ⟨88980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum564 (mem444 Elkies28.K28Z041.datum564 hm2) ⟨88981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148497

namespace Row148498
local instance : Fact (Nat.Prime 1147621) := ⟨Elkies28.K28Z041.datum574.prime⟩
noncomputable def split : SplitData 1147621 where
  t0 := Elkies28.K28Z041.datum574.translatedRoot
  t1 := Elkies28.K28Z041.datum575.translatedRoot
  t2 := Elkies28.K28Z041.datum576.translatedRoot
  exponent := Elkies28.K28Z041.datum574.exponent
  root0 := Elkies28.K28Z041.datum574.root
  root1 := Elkies28.K28Z041.datum575.root
  root2 := Elkies28.K28Z041.datum576.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88991, by decide⟩ ⟨88992, by decide⟩ ⟨88993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148498) = [(88991, 2), (88992, 2), (88993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum574 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum575 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum576 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum574 (mem444 Elkies28.K28Z041.datum574 hm0) ⟨88991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum575 (mem444 Elkies28.K28Z041.datum575 hm1) ⟨88992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum576 (mem444 Elkies28.K28Z041.datum576 hm2) ⟨88993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148498

namespace Row148499
local instance : Fact (Nat.Prime 1147637) := ⟨Elkies28.K28Z041.datum577.prime⟩
noncomputable def split : SplitData 1147637 where
  t0 := Elkies28.K28Z041.datum577.translatedRoot
  t1 := Elkies28.K28Z041.datum578.translatedRoot
  t2 := Elkies28.K28Z041.datum579.translatedRoot
  exponent := Elkies28.K28Z041.datum577.exponent
  root0 := Elkies28.K28Z041.datum577.root
  root1 := Elkies28.K28Z041.datum578.root
  root2 := Elkies28.K28Z041.datum579.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88994, by decide⟩ ⟨88995, by decide⟩ ⟨88996, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148499) = [(88994, 2), (88995, 2), (88996, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum577 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum578 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum579 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum577 (mem444 Elkies28.K28Z041.datum577 hm0) ⟨88994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum578 (mem444 Elkies28.K28Z041.datum578 hm1) ⟨88995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum579 (mem444 Elkies28.K28Z041.datum579 hm2) ⟨88996, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148499

namespace Row148500
local instance : Fact (Nat.Prime 1147669) := ⟨Elkies28.K28Z041.datum581.prime⟩
noncomputable def split : SplitData 1147669 where
  t0 := Elkies28.K28Z041.datum581.translatedRoot
  t1 := Elkies28.K28Z041.datum582.translatedRoot
  t2 := Elkies28.K28Z041.datum583.translatedRoot
  exponent := Elkies28.K28Z041.datum581.exponent
  root0 := Elkies28.K28Z041.datum581.root
  root1 := Elkies28.K28Z041.datum582.root
  root2 := Elkies28.K28Z041.datum583.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨88998, by decide⟩ ⟨88999, by decide⟩ ⟨89000, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148500) = [(88998, 2), (88999, 2), (89000, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum581 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum582 ∈ Elkies28.K28C444.rawData := by simp [Elkies28.K28C444.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum583 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum581 (mem444 Elkies28.K28Z041.datum581 hm0) ⟨88998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum582 (mem444 Elkies28.K28Z041.datum582 hm1) ⟨88999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum583 (mem445 Elkies28.K28Z041.datum583 hm2) ⟨89000, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148500

namespace Row148501
local instance : Fact (Nat.Prime 1147711) := ⟨Elkies28.K28Z041.datum585.prime⟩
noncomputable def split : SplitData 1147711 where
  t0 := Elkies28.K28Z041.datum585.translatedRoot
  t1 := Elkies28.K28Z041.datum586.translatedRoot
  t2 := Elkies28.K28Z041.datum587.translatedRoot
  exponent := Elkies28.K28Z041.datum585.exponent
  root0 := Elkies28.K28Z041.datum585.root
  root1 := Elkies28.K28Z041.datum586.root
  root2 := Elkies28.K28Z041.datum587.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89002, by decide⟩ ⟨89003, by decide⟩ ⟨89004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148501) = [(89002, 2), (89003, 2), (89004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum585 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum586 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum587 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum585 (mem445 Elkies28.K28Z041.datum585 hm0) ⟨89002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum586 (mem445 Elkies28.K28Z041.datum586 hm1) ⟨89003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum587 (mem445 Elkies28.K28Z041.datum587 hm2) ⟨89004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148501

namespace Row148502
local instance : Fact (Nat.Prime 1147889) := ⟨Elkies28.K28Z041.datum594.prime⟩
noncomputable def split : SplitData 1147889 where
  t0 := Elkies28.K28Z041.datum594.translatedRoot
  t1 := Elkies28.K28Z041.datum595.translatedRoot
  t2 := Elkies28.K28Z041.datum596.translatedRoot
  exponent := Elkies28.K28Z041.datum594.exponent
  root0 := Elkies28.K28Z041.datum594.root
  root1 := Elkies28.K28Z041.datum595.root
  root2 := Elkies28.K28Z041.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89011, by decide⟩ ⟨89012, by decide⟩ ⟨89013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148502) = [(89011, 2), (89012, 2), (89013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum594 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum595 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum596 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum594 (mem445 Elkies28.K28Z041.datum594 hm0) ⟨89011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum595 (mem445 Elkies28.K28Z041.datum595 hm1) ⟨89012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum596 (mem445 Elkies28.K28Z041.datum596 hm2) ⟨89013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148502

namespace Row148503
local instance : Fact (Nat.Prime 1147903) := ⟨Elkies28.K28Z041.datum598.prime⟩
noncomputable def split : SplitData 1147903 where
  t0 := Elkies28.K28Z041.datum598.translatedRoot
  t1 := Elkies28.K28Z041.datum599.translatedRoot
  t2 := Elkies28.K28Z041.datum600.translatedRoot
  exponent := Elkies28.K28Z041.datum598.exponent
  root0 := Elkies28.K28Z041.datum598.root
  root1 := Elkies28.K28Z041.datum599.root
  root2 := Elkies28.K28Z041.datum600.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89015, by decide⟩ ⟨89016, by decide⟩ ⟨89017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148503) = [(89015, 2), (89016, 2), (89017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum598 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum599 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum600 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum598 (mem445 Elkies28.K28Z041.datum598 hm0) ⟨89015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum599 (mem445 Elkies28.K28Z041.datum599 hm1) ⟨89016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum600 (mem445 Elkies28.K28Z041.datum600 hm2) ⟨89017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148503

namespace Row148504
local instance : Fact (Nat.Prime 1147921) := ⟨Elkies28.K28Z041.datum601.prime⟩
noncomputable def split : SplitData 1147921 where
  t0 := Elkies28.K28Z041.datum601.translatedRoot
  t1 := Elkies28.K28Z041.datum602.translatedRoot
  t2 := Elkies28.K28Z041.datum603.translatedRoot
  exponent := Elkies28.K28Z041.datum601.exponent
  root0 := Elkies28.K28Z041.datum601.root
  root1 := Elkies28.K28Z041.datum602.root
  root2 := Elkies28.K28Z041.datum603.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89018, by decide⟩ ⟨89019, by decide⟩ ⟨89020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148504) = [(89018, 2), (89019, 2), (89020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum601 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum602 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum603 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum601 (mem445 Elkies28.K28Z041.datum601 hm0) ⟨89018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum602 (mem445 Elkies28.K28Z041.datum602 hm1) ⟨89019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum603 (mem445 Elkies28.K28Z041.datum603 hm2) ⟨89020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148504

namespace Row148505
local instance : Fact (Nat.Prime 1148029) := ⟨Elkies28.K28Z041.datum609.prime⟩
noncomputable def split : SplitData 1148029 where
  t0 := Elkies28.K28Z041.datum609.translatedRoot
  t1 := Elkies28.K28Z041.datum610.translatedRoot
  t2 := Elkies28.K28Z041.datum611.translatedRoot
  exponent := Elkies28.K28Z041.datum609.exponent
  root0 := Elkies28.K28Z041.datum609.root
  root1 := Elkies28.K28Z041.datum610.root
  root2 := Elkies28.K28Z041.datum611.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89026, by decide⟩ ⟨89027, by decide⟩ ⟨89028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148505) = [(89026, 2), (89027, 2), (89028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum609 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum610 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum611 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum609 (mem445 Elkies28.K28Z041.datum609 hm0) ⟨89026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum610 (mem445 Elkies28.K28Z041.datum610 hm1) ⟨89027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum611 (mem445 Elkies28.K28Z041.datum611 hm2) ⟨89028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148505

namespace Row148506
local instance : Fact (Nat.Prime 1148047) := ⟨Elkies28.K28Z041.datum613.prime⟩
noncomputable def split : SplitData 1148047 where
  t0 := Elkies28.K28Z041.datum613.translatedRoot
  t1 := Elkies28.K28Z041.datum614.translatedRoot
  t2 := Elkies28.K28Z041.datum615.translatedRoot
  exponent := Elkies28.K28Z041.datum613.exponent
  root0 := Elkies28.K28Z041.datum613.root
  root1 := Elkies28.K28Z041.datum614.root
  root2 := Elkies28.K28Z041.datum615.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89030, by decide⟩ ⟨89031, by decide⟩ ⟨89032, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148506) = [(89030, 2), (89031, 2), (89032, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum613 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum614 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum615 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum613 (mem445 Elkies28.K28Z041.datum613 hm0) ⟨89030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum614 (mem445 Elkies28.K28Z041.datum614 hm1) ⟨89031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum615 (mem445 Elkies28.K28Z041.datum615 hm2) ⟨89032, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148506

namespace Row148507
local instance : Fact (Nat.Prime 1148087) := ⟨Elkies28.K28Z041.datum616.prime⟩
noncomputable def split : SplitData 1148087 where
  t0 := Elkies28.K28Z041.datum616.translatedRoot
  t1 := Elkies28.K28Z041.datum617.translatedRoot
  t2 := Elkies28.K28Z041.datum618.translatedRoot
  exponent := Elkies28.K28Z041.datum616.exponent
  root0 := Elkies28.K28Z041.datum616.root
  root1 := Elkies28.K28Z041.datum617.root
  root2 := Elkies28.K28Z041.datum618.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89033, by decide⟩ ⟨89034, by decide⟩ ⟨89035, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148507) = [(89033, 2), (89034, 2), (89035, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum616 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum617 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum618 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum616 (mem445 Elkies28.K28Z041.datum616 hm0) ⟨89033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum617 (mem445 Elkies28.K28Z041.datum617 hm1) ⟨89034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum618 (mem445 Elkies28.K28Z041.datum618 hm2) ⟨89035, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148507

namespace Row148508
local instance : Fact (Nat.Prime 1148111) := ⟨Elkies28.K28Z041.datum621.prime⟩
noncomputable def split : SplitData 1148111 where
  t0 := Elkies28.K28Z041.datum621.translatedRoot
  t1 := Elkies28.K28Z041.datum622.translatedRoot
  t2 := Elkies28.K28Z041.datum623.translatedRoot
  exponent := Elkies28.K28Z041.datum621.exponent
  root0 := Elkies28.K28Z041.datum621.root
  root1 := Elkies28.K28Z041.datum622.root
  root2 := Elkies28.K28Z041.datum623.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89038, by decide⟩ ⟨89039, by decide⟩ ⟨89040, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148508) = [(89038, 2), (89039, 2), (89040, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum621 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum622 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum623 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum621 (mem445 Elkies28.K28Z041.datum621 hm0) ⟨89038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum622 (mem445 Elkies28.K28Z041.datum622 hm1) ⟨89039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum623 (mem445 Elkies28.K28Z041.datum623 hm2) ⟨89040, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148508

namespace Row148509
local instance : Fact (Nat.Prime 1148219) := ⟨Elkies28.K28Z041.datum624.prime⟩
noncomputable def split : SplitData 1148219 where
  t0 := Elkies28.K28Z041.datum624.translatedRoot
  t1 := Elkies28.K28Z041.datum625.translatedRoot
  t2 := Elkies28.K28Z041.datum626.translatedRoot
  exponent := Elkies28.K28Z041.datum624.exponent
  root0 := Elkies28.K28Z041.datum624.root
  root1 := Elkies28.K28Z041.datum625.root
  root2 := Elkies28.K28Z041.datum626.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89041, by decide⟩ ⟨89042, by decide⟩ ⟨89043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148509) = [(89041, 2), (89042, 2), (89043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum624 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum625 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum626 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum624 (mem445 Elkies28.K28Z041.datum624 hm0) ⟨89041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum625 (mem445 Elkies28.K28Z041.datum625 hm1) ⟨89042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum626 (mem445 Elkies28.K28Z041.datum626 hm2) ⟨89043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148509

namespace Row148510
local instance : Fact (Nat.Prime 1148261) := ⟨Elkies28.K28Z041.datum627.prime⟩
noncomputable def split : SplitData 1148261 where
  t0 := Elkies28.K28Z041.datum627.translatedRoot
  t1 := Elkies28.K28Z041.datum628.translatedRoot
  t2 := Elkies28.K28Z041.datum629.translatedRoot
  exponent := Elkies28.K28Z041.datum627.exponent
  root0 := Elkies28.K28Z041.datum627.root
  root1 := Elkies28.K28Z041.datum628.root
  root2 := Elkies28.K28Z041.datum629.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89044, by decide⟩ ⟨89045, by decide⟩ ⟨89046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148510) = [(89044, 2), (89045, 2), (89046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum627 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum628 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum629 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum627 (mem445 Elkies28.K28Z041.datum627 hm0) ⟨89044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum628 (mem445 Elkies28.K28Z041.datum628 hm1) ⟨89045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum629 (mem445 Elkies28.K28Z041.datum629 hm2) ⟨89046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148510

namespace Row148511
local instance : Fact (Nat.Prime 1148453) := ⟨Elkies28.K28Z041.datum634.prime⟩
noncomputable def split : SplitData 1148453 where
  t0 := Elkies28.K28Z041.datum634.translatedRoot
  t1 := Elkies28.K28Z041.datum635.translatedRoot
  t2 := Elkies28.K28Z041.datum636.translatedRoot
  exponent := Elkies28.K28Z041.datum634.exponent
  root0 := Elkies28.K28Z041.datum634.root
  root1 := Elkies28.K28Z041.datum635.root
  root2 := Elkies28.K28Z041.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89051, by decide⟩ ⟨89052, by decide⟩ ⟨89053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148511) = [(89051, 2), (89052, 2), (89053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum634 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum635 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum636 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum634 (mem445 Elkies28.K28Z041.datum634 hm0) ⟨89051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum635 (mem445 Elkies28.K28Z041.datum635 hm1) ⟨89052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum636 (mem445 Elkies28.K28Z041.datum636 hm2) ⟨89053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148511

namespace Row148512
local instance : Fact (Nat.Prime 1148933) := ⟨Elkies28.K28Z041.datum653.prime⟩
noncomputable def split : SplitData 1148933 where
  t0 := Elkies28.K28Z041.datum653.translatedRoot
  t1 := Elkies28.K28Z041.datum654.translatedRoot
  t2 := Elkies28.K28Z041.datum655.translatedRoot
  exponent := Elkies28.K28Z041.datum653.exponent
  root0 := Elkies28.K28Z041.datum653.root
  root1 := Elkies28.K28Z041.datum654.root
  root2 := Elkies28.K28Z041.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89070, by decide⟩ ⟨89071, by decide⟩ ⟨89072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148512) = [(89070, 2), (89071, 2), (89072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum653 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum654 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum655 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum653 (mem445 Elkies28.K28Z041.datum653 hm0) ⟨89070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum654 (mem445 Elkies28.K28Z041.datum654 hm1) ⟨89071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum655 (mem445 Elkies28.K28Z041.datum655 hm2) ⟨89072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148512

namespace Row148513
local instance : Fact (Nat.Prime 1148941) := ⟨Elkies28.K28Z041.datum656.prime⟩
noncomputable def split : SplitData 1148941 where
  t0 := Elkies28.K28Z041.datum656.translatedRoot
  t1 := Elkies28.K28Z041.datum657.translatedRoot
  t2 := Elkies28.K28Z041.datum658.translatedRoot
  exponent := Elkies28.K28Z041.datum656.exponent
  root0 := Elkies28.K28Z041.datum656.root
  root1 := Elkies28.K28Z041.datum657.root
  root2 := Elkies28.K28Z041.datum658.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89073, by decide⟩ ⟨89074, by decide⟩ ⟨89075, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148513) = [(89073, 2), (89074, 2), (89075, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum656 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum657 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum658 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum656 (mem445 Elkies28.K28Z041.datum656 hm0) ⟨89073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum657 (mem445 Elkies28.K28Z041.datum657 hm1) ⟨89074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum658 (mem445 Elkies28.K28Z041.datum658 hm2) ⟨89075, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148513

namespace Row148514
local instance : Fact (Nat.Prime 1148977) := ⟨Elkies28.K28Z041.datum662.prime⟩
noncomputable def split : SplitData 1148977 where
  t0 := Elkies28.K28Z041.datum662.translatedRoot
  t1 := Elkies28.K28Z041.datum663.translatedRoot
  t2 := Elkies28.K28Z041.datum664.translatedRoot
  exponent := Elkies28.K28Z041.datum662.exponent
  root0 := Elkies28.K28Z041.datum662.root
  root1 := Elkies28.K28Z041.datum663.root
  root2 := Elkies28.K28Z041.datum664.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89079, by decide⟩ ⟨89080, by decide⟩ ⟨89081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148514) = [(89079, 2), (89080, 2), (89081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum662 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum663 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum664 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum662 (mem445 Elkies28.K28Z041.datum662 hm0) ⟨89079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum663 (mem445 Elkies28.K28Z041.datum663 hm1) ⟨89080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum664 (mem445 Elkies28.K28Z041.datum664 hm2) ⟨89081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148514

namespace Row148515
local instance : Fact (Nat.Prime 1149053) := ⟨Elkies28.K28Z041.datum668.prime⟩
noncomputable def split : SplitData 1149053 where
  t0 := Elkies28.K28Z041.datum668.translatedRoot
  t1 := Elkies28.K28Z041.datum669.translatedRoot
  t2 := Elkies28.K28Z041.datum670.translatedRoot
  exponent := Elkies28.K28Z041.datum668.exponent
  root0 := Elkies28.K28Z041.datum668.root
  root1 := Elkies28.K28Z041.datum669.root
  root2 := Elkies28.K28Z041.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89085, by decide⟩ ⟨89086, by decide⟩ ⟨89087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148515) = [(89085, 2), (89086, 2), (89087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum668 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum669 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum670 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum668 (mem445 Elkies28.K28Z041.datum668 hm0) ⟨89085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum669 (mem445 Elkies28.K28Z041.datum669 hm1) ⟨89086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum670 (mem445 Elkies28.K28Z041.datum670 hm2) ⟨89087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148515

namespace Row148516
local instance : Fact (Nat.Prime 1149059) := ⟨Elkies28.K28Z041.datum671.prime⟩
noncomputable def split : SplitData 1149059 where
  t0 := Elkies28.K28Z041.datum671.translatedRoot
  t1 := Elkies28.K28Z041.datum672.translatedRoot
  t2 := Elkies28.K28Z041.datum673.translatedRoot
  exponent := Elkies28.K28Z041.datum671.exponent
  root0 := Elkies28.K28Z041.datum671.root
  root1 := Elkies28.K28Z041.datum672.root
  root2 := Elkies28.K28Z041.datum673.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89088, by decide⟩ ⟨89089, by decide⟩ ⟨89090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148516) = [(89088, 2), (89089, 2), (89090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum671 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum672 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum673 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum671 (mem445 Elkies28.K28Z041.datum671 hm0) ⟨89088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum672 (mem445 Elkies28.K28Z041.datum672 hm1) ⟨89089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum673 (mem445 Elkies28.K28Z041.datum673 hm2) ⟨89090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148516

namespace Row148517
local instance : Fact (Nat.Prime 1149061) := ⟨Elkies28.K28Z041.datum674.prime⟩
noncomputable def split : SplitData 1149061 where
  t0 := Elkies28.K28Z041.datum674.translatedRoot
  t1 := Elkies28.K28Z041.datum675.translatedRoot
  t2 := Elkies28.K28Z041.datum676.translatedRoot
  exponent := Elkies28.K28Z041.datum674.exponent
  root0 := Elkies28.K28Z041.datum674.root
  root1 := Elkies28.K28Z041.datum675.root
  root2 := Elkies28.K28Z041.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89091, by decide⟩ ⟨89092, by decide⟩ ⟨89093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148517) = [(89091, 2), (89092, 2), (89093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum674 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum675 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum676 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum674 (mem445 Elkies28.K28Z041.datum674 hm0) ⟨89091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum675 (mem445 Elkies28.K28Z041.datum675 hm1) ⟨89092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum676 (mem445 Elkies28.K28Z041.datum676 hm2) ⟨89093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148517

namespace Row148518
local instance : Fact (Nat.Prime 1149131) := ⟨Elkies28.K28Z041.datum677.prime⟩
noncomputable def split : SplitData 1149131 where
  t0 := Elkies28.K28Z041.datum677.translatedRoot
  t1 := Elkies28.K28Z041.datum678.translatedRoot
  t2 := Elkies28.K28Z041.datum679.translatedRoot
  exponent := Elkies28.K28Z041.datum677.exponent
  root0 := Elkies28.K28Z041.datum677.root
  root1 := Elkies28.K28Z041.datum678.root
  root2 := Elkies28.K28Z041.datum679.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89094, by decide⟩ ⟨89095, by decide⟩ ⟨89096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148518) = [(89094, 2), (89095, 2), (89096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum677 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum678 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum679 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum677 (mem445 Elkies28.K28Z041.datum677 hm0) ⟨89094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum678 (mem445 Elkies28.K28Z041.datum678 hm1) ⟨89095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum679 (mem445 Elkies28.K28Z041.datum679 hm2) ⟨89096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148518

namespace Row148519
local instance : Fact (Nat.Prime 1149191) := ⟨Elkies28.K28Z041.datum683.prime⟩
noncomputable def split : SplitData 1149191 where
  t0 := Elkies28.K28Z041.datum683.translatedRoot
  t1 := Elkies28.K28Z041.datum684.translatedRoot
  t2 := Elkies28.K28Z041.datum685.translatedRoot
  exponent := Elkies28.K28Z041.datum683.exponent
  root0 := Elkies28.K28Z041.datum683.root
  root1 := Elkies28.K28Z041.datum684.root
  root2 := Elkies28.K28Z041.datum685.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89100, by decide⟩ ⟨89101, by decide⟩ ⟨89102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148519) = [(89100, 2), (89101, 2), (89102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum683 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum684 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum685 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum683 (mem445 Elkies28.K28Z041.datum683 hm0) ⟨89100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum684 (mem445 Elkies28.K28Z041.datum684 hm1) ⟨89101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum685 (mem445 Elkies28.K28Z041.datum685 hm2) ⟨89102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148519

namespace Row148520
local instance : Fact (Nat.Prime 1149209) := ⟨Elkies28.K28Z041.datum687.prime⟩
noncomputable def split : SplitData 1149209 where
  t0 := Elkies28.K28Z041.datum687.translatedRoot
  t1 := Elkies28.K28Z041.datum688.translatedRoot
  t2 := Elkies28.K28Z041.datum689.translatedRoot
  exponent := Elkies28.K28Z041.datum687.exponent
  root0 := Elkies28.K28Z041.datum687.root
  root1 := Elkies28.K28Z041.datum688.root
  root2 := Elkies28.K28Z041.datum689.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89104, by decide⟩ ⟨89105, by decide⟩ ⟨89106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148520) = [(89104, 2), (89105, 2), (89106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum687 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum688 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum689 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum687 (mem445 Elkies28.K28Z041.datum687 hm0) ⟨89104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum688 (mem445 Elkies28.K28Z041.datum688 hm1) ⟨89105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum689 (mem445 Elkies28.K28Z041.datum689 hm2) ⟨89106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148520

namespace Row148521
local instance : Fact (Nat.Prime 1149259) := ⟨Elkies28.K28Z041.datum691.prime⟩
noncomputable def split : SplitData 1149259 where
  t0 := Elkies28.K28Z041.datum691.translatedRoot
  t1 := Elkies28.K28Z041.datum692.translatedRoot
  t2 := Elkies28.K28Z041.datum693.translatedRoot
  exponent := Elkies28.K28Z041.datum691.exponent
  root0 := Elkies28.K28Z041.datum691.root
  root1 := Elkies28.K28Z041.datum692.root
  root2 := Elkies28.K28Z041.datum693.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89108, by decide⟩ ⟨89109, by decide⟩ ⟨89110, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148521) = [(89108, 2), (89109, 2), (89110, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum691 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum692 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum693 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum691 (mem445 Elkies28.K28Z041.datum691 hm0) ⟨89108, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum692 (mem445 Elkies28.K28Z041.datum692 hm1) ⟨89109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum693 (mem445 Elkies28.K28Z041.datum693 hm2) ⟨89110, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148521

namespace Row148522
local instance : Fact (Nat.Prime 1149341) := ⟨Elkies28.K28Z041.datum695.prime⟩
noncomputable def split : SplitData 1149341 where
  t0 := Elkies28.K28Z041.datum695.translatedRoot
  t1 := Elkies28.K28Z041.datum696.translatedRoot
  t2 := Elkies28.K28Z041.datum697.translatedRoot
  exponent := Elkies28.K28Z041.datum695.exponent
  root0 := Elkies28.K28Z041.datum695.root
  root1 := Elkies28.K28Z041.datum696.root
  root2 := Elkies28.K28Z041.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89112, by decide⟩ ⟨89113, by decide⟩ ⟨89114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148522) = [(89112, 2), (89113, 2), (89114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum695 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum696 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum697 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum695 (mem445 Elkies28.K28Z041.datum695 hm0) ⟨89112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum696 (mem445 Elkies28.K28Z041.datum696 hm1) ⟨89113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum697 (mem445 Elkies28.K28Z041.datum697 hm2) ⟨89114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148522

namespace Row148523
local instance : Fact (Nat.Prime 1149361) := ⟨Elkies28.K28Z041.datum699.prime⟩
noncomputable def split : SplitData 1149361 where
  t0 := Elkies28.K28Z041.datum699.translatedRoot
  t1 := Elkies28.K28Z041.datum700.translatedRoot
  t2 := Elkies28.K28Z041.datum701.translatedRoot
  exponent := Elkies28.K28Z041.datum699.exponent
  root0 := Elkies28.K28Z041.datum699.root
  root1 := Elkies28.K28Z041.datum700.root
  root2 := Elkies28.K28Z041.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89116, by decide⟩ ⟨89117, by decide⟩ ⟨89118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148523) = [(89116, 2), (89117, 2), (89118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum699 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum700 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum701 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum699 (mem445 Elkies28.K28Z041.datum699 hm0) ⟨89116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum700 (mem445 Elkies28.K28Z041.datum700 hm1) ⟨89117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum701 (mem445 Elkies28.K28Z041.datum701 hm2) ⟨89118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148523

namespace Row148524
local instance : Fact (Nat.Prime 1149403) := ⟨Elkies28.K28Z041.datum703.prime⟩
noncomputable def split : SplitData 1149403 where
  t0 := Elkies28.K28Z041.datum703.translatedRoot
  t1 := Elkies28.K28Z041.datum704.translatedRoot
  t2 := Elkies28.K28Z041.datum705.translatedRoot
  exponent := Elkies28.K28Z041.datum703.exponent
  root0 := Elkies28.K28Z041.datum703.root
  root1 := Elkies28.K28Z041.datum704.root
  root2 := Elkies28.K28Z041.datum705.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89120, by decide⟩ ⟨89121, by decide⟩ ⟨89122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148524) = [(89120, 2), (89121, 2), (89122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum703 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum704 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum705 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum703 (mem445 Elkies28.K28Z041.datum703 hm0) ⟨89120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum704 (mem445 Elkies28.K28Z041.datum704 hm1) ⟨89121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum705 (mem445 Elkies28.K28Z041.datum705 hm2) ⟨89122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148524

namespace Row148525
local instance : Fact (Nat.Prime 1149469) := ⟨Elkies28.K28Z041.datum710.prime⟩
noncomputable def split : SplitData 1149469 where
  t0 := Elkies28.K28Z041.datum710.translatedRoot
  t1 := Elkies28.K28Z041.datum711.translatedRoot
  t2 := Elkies28.K28Z041.datum712.translatedRoot
  exponent := Elkies28.K28Z041.datum710.exponent
  root0 := Elkies28.K28Z041.datum710.root
  root1 := Elkies28.K28Z041.datum711.root
  root2 := Elkies28.K28Z041.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89127, by decide⟩ ⟨89128, by decide⟩ ⟨89129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148525) = [(89127, 2), (89128, 2), (89129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum710 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum711 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum712 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum710 (mem445 Elkies28.K28Z041.datum710 hm0) ⟨89127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum711 (mem445 Elkies28.K28Z041.datum711 hm1) ⟨89128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum712 (mem445 Elkies28.K28Z041.datum712 hm2) ⟨89129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148525

namespace Row148526
local instance : Fact (Nat.Prime 1149509) := ⟨Elkies28.K28Z041.datum716.prime⟩
noncomputable def split : SplitData 1149509 where
  t0 := Elkies28.K28Z041.datum716.translatedRoot
  t1 := Elkies28.K28Z041.datum717.translatedRoot
  t2 := Elkies28.K28Z041.datum718.translatedRoot
  exponent := Elkies28.K28Z041.datum716.exponent
  root0 := Elkies28.K28Z041.datum716.root
  root1 := Elkies28.K28Z041.datum717.root
  root2 := Elkies28.K28Z041.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89133, by decide⟩ ⟨89134, by decide⟩ ⟨89135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148526) = [(89133, 2), (89134, 2), (89135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum716 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum717 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum718 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum716 (mem445 Elkies28.K28Z041.datum716 hm0) ⟨89133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum717 (mem445 Elkies28.K28Z041.datum717 hm1) ⟨89134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum718 (mem445 Elkies28.K28Z041.datum718 hm2) ⟨89135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148526

namespace Row148527
local instance : Fact (Nat.Prime 1149539) := ⟨Elkies28.K28Z041.datum721.prime⟩
noncomputable def split : SplitData 1149539 where
  t0 := Elkies28.K28Z041.datum721.translatedRoot
  t1 := Elkies28.K28Z041.datum722.translatedRoot
  t2 := Elkies28.K28Z041.datum723.translatedRoot
  exponent := Elkies28.K28Z041.datum721.exponent
  root0 := Elkies28.K28Z041.datum721.root
  root1 := Elkies28.K28Z041.datum722.root
  root2 := Elkies28.K28Z041.datum723.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89138, by decide⟩ ⟨89139, by decide⟩ ⟨89140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148527) = [(89138, 2), (89139, 2), (89140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum721 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum722 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum723 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum721 (mem445 Elkies28.K28Z041.datum721 hm0) ⟨89138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum722 (mem445 Elkies28.K28Z041.datum722 hm1) ⟨89139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum723 (mem445 Elkies28.K28Z041.datum723 hm2) ⟨89140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148527

namespace Row148528
local instance : Fact (Nat.Prime 1149569) := ⟨Elkies28.K28Z041.datum724.prime⟩
noncomputable def split : SplitData 1149569 where
  t0 := Elkies28.K28Z041.datum724.translatedRoot
  t1 := Elkies28.K28Z041.datum725.translatedRoot
  t2 := Elkies28.K28Z041.datum726.translatedRoot
  exponent := Elkies28.K28Z041.datum724.exponent
  root0 := Elkies28.K28Z041.datum724.root
  root1 := Elkies28.K28Z041.datum725.root
  root2 := Elkies28.K28Z041.datum726.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89141, by decide⟩ ⟨89142, by decide⟩ ⟨89143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148528) = [(89141, 2), (89142, 2), (89143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum724 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum725 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum726 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum724 (mem445 Elkies28.K28Z041.datum724 hm0) ⟨89141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum725 (mem445 Elkies28.K28Z041.datum725 hm1) ⟨89142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum726 (mem445 Elkies28.K28Z041.datum726 hm2) ⟨89143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148528

namespace Row148529
local instance : Fact (Nat.Prime 1149679) := ⟨Elkies28.K28Z041.datum731.prime⟩
noncomputable def split : SplitData 1149679 where
  t0 := Elkies28.K28Z041.datum731.translatedRoot
  t1 := Elkies28.K28Z041.datum732.translatedRoot
  t2 := Elkies28.K28Z041.datum733.translatedRoot
  exponent := Elkies28.K28Z041.datum731.exponent
  root0 := Elkies28.K28Z041.datum731.root
  root1 := Elkies28.K28Z041.datum732.root
  root2 := Elkies28.K28Z041.datum733.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89148, by decide⟩ ⟨89149, by decide⟩ ⟨89150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148529) = [(89148, 2), (89149, 2), (89150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum731 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum732 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum733 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum731 (mem445 Elkies28.K28Z041.datum731 hm0) ⟨89148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum732 (mem445 Elkies28.K28Z041.datum732 hm1) ⟨89149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum733 (mem445 Elkies28.K28Z041.datum733 hm2) ⟨89150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148529

namespace Row148530
local instance : Fact (Nat.Prime 1149773) := ⟨Elkies28.K28Z041.datum735.prime⟩
noncomputable def split : SplitData 1149773 where
  t0 := Elkies28.K28Z041.datum735.translatedRoot
  t1 := Elkies28.K28Z041.datum736.translatedRoot
  t2 := Elkies28.K28Z041.datum737.translatedRoot
  exponent := Elkies28.K28Z041.datum735.exponent
  root0 := Elkies28.K28Z041.datum735.root
  root1 := Elkies28.K28Z041.datum736.root
  root2 := Elkies28.K28Z041.datum737.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89152, by decide⟩ ⟨89153, by decide⟩ ⟨89154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148530) = [(89152, 2), (89153, 2), (89154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum735 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum736 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum737 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum735 (mem445 Elkies28.K28Z041.datum735 hm0) ⟨89152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum736 (mem445 Elkies28.K28Z041.datum736 hm1) ⟨89153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum737 (mem445 Elkies28.K28Z041.datum737 hm2) ⟨89154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148530

namespace Row148531
local instance : Fact (Nat.Prime 1149887) := ⟨Elkies28.K28Z041.datum741.prime⟩
noncomputable def split : SplitData 1149887 where
  t0 := Elkies28.K28Z041.datum741.translatedRoot
  t1 := Elkies28.K28Z041.datum742.translatedRoot
  t2 := Elkies28.K28Z041.datum743.translatedRoot
  exponent := Elkies28.K28Z041.datum741.exponent
  root0 := Elkies28.K28Z041.datum741.root
  root1 := Elkies28.K28Z041.datum742.root
  root2 := Elkies28.K28Z041.datum743.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89158, by decide⟩ ⟨89159, by decide⟩ ⟨89160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148531) = [(89158, 2), (89159, 2), (89160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum741 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum742 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum743 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum741 (mem445 Elkies28.K28Z041.datum741 hm0) ⟨89158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum742 (mem445 Elkies28.K28Z041.datum742 hm1) ⟨89159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum743 (mem445 Elkies28.K28Z041.datum743 hm2) ⟨89160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148531

namespace Row148532
local instance : Fact (Nat.Prime 1149971) := ⟨Elkies28.K28Z041.datum749.prime⟩
noncomputable def split : SplitData 1149971 where
  t0 := Elkies28.K28Z041.datum749.translatedRoot
  t1 := Elkies28.K28Z041.datum750.translatedRoot
  t2 := Elkies28.K28Z041.datum751.translatedRoot
  exponent := Elkies28.K28Z041.datum749.exponent
  root0 := Elkies28.K28Z041.datum749.root
  root1 := Elkies28.K28Z041.datum750.root
  root2 := Elkies28.K28Z041.datum751.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89166, by decide⟩ ⟨89167, by decide⟩ ⟨89168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148532) = [(89166, 2), (89167, 2), (89168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum749 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum750 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum751 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum749 (mem445 Elkies28.K28Z041.datum749 hm0) ⟨89166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum750 (mem445 Elkies28.K28Z041.datum750 hm1) ⟨89167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum751 (mem445 Elkies28.K28Z041.datum751 hm2) ⟨89168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148532

namespace Row148533
local instance : Fact (Nat.Prime 1149989) := ⟨Elkies28.K28Z041.datum752.prime⟩
noncomputable def split : SplitData 1149989 where
  t0 := Elkies28.K28Z041.datum752.translatedRoot
  t1 := Elkies28.K28Z041.datum753.translatedRoot
  t2 := Elkies28.K28Z041.datum754.translatedRoot
  exponent := Elkies28.K28Z041.datum752.exponent
  root0 := Elkies28.K28Z041.datum752.root
  root1 := Elkies28.K28Z041.datum753.root
  root2 := Elkies28.K28Z041.datum754.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89169, by decide⟩ ⟨89170, by decide⟩ ⟨89171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148533) = [(89169, 2), (89170, 2), (89171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum752 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum753 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum754 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum752 (mem445 Elkies28.K28Z041.datum752 hm0) ⟨89169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum753 (mem445 Elkies28.K28Z041.datum753 hm1) ⟨89170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum754 (mem445 Elkies28.K28Z041.datum754 hm2) ⟨89171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148533

namespace Row148534
local instance : Fact (Nat.Prime 1150031) := ⟨Elkies28.K28Z041.datum756.prime⟩
noncomputable def split : SplitData 1150031 where
  t0 := Elkies28.K28Z041.datum756.translatedRoot
  t1 := Elkies28.K28Z041.datum757.translatedRoot
  t2 := Elkies28.K28Z041.datum758.translatedRoot
  exponent := Elkies28.K28Z041.datum756.exponent
  root0 := Elkies28.K28Z041.datum756.root
  root1 := Elkies28.K28Z041.datum757.root
  root2 := Elkies28.K28Z041.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89173, by decide⟩ ⟨89174, by decide⟩ ⟨89175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148534) = [(89173, 2), (89174, 2), (89175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum756 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum757 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum758 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum756 (mem445 Elkies28.K28Z041.datum756 hm0) ⟨89173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum757 (mem445 Elkies28.K28Z041.datum757 hm1) ⟨89174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum758 (mem445 Elkies28.K28Z041.datum758 hm2) ⟨89175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148534

namespace Row148535
local instance : Fact (Nat.Prime 1150117) := ⟨Elkies28.K28Z041.datum762.prime⟩
noncomputable def split : SplitData 1150117 where
  t0 := Elkies28.K28Z041.datum762.translatedRoot
  t1 := Elkies28.K28Z041.datum763.translatedRoot
  t2 := Elkies28.K28Z041.datum764.translatedRoot
  exponent := Elkies28.K28Z041.datum762.exponent
  root0 := Elkies28.K28Z041.datum762.root
  root1 := Elkies28.K28Z041.datum763.root
  root2 := Elkies28.K28Z041.datum764.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89179, by decide⟩ ⟨89180, by decide⟩ ⟨89181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148535) = [(89179, 2), (89180, 2), (89181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum762 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum763 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum764 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum762 (mem445 Elkies28.K28Z041.datum762 hm0) ⟨89179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum763 (mem445 Elkies28.K28Z041.datum763 hm1) ⟨89180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum764 (mem445 Elkies28.K28Z041.datum764 hm2) ⟨89181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148535

namespace Row148536
local instance : Fact (Nat.Prime 1150151) := ⟨Elkies28.K28Z041.datum766.prime⟩
noncomputable def split : SplitData 1150151 where
  t0 := Elkies28.K28Z041.datum766.translatedRoot
  t1 := Elkies28.K28Z041.datum767.translatedRoot
  t2 := Elkies28.K28Z041.datum768.translatedRoot
  exponent := Elkies28.K28Z041.datum766.exponent
  root0 := Elkies28.K28Z041.datum766.root
  root1 := Elkies28.K28Z041.datum767.root
  root2 := Elkies28.K28Z041.datum768.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89183, by decide⟩ ⟨89184, by decide⟩ ⟨89185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148536) = [(89183, 2), (89184, 2), (89185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum766 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum767 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum768 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum766 (mem445 Elkies28.K28Z041.datum766 hm0) ⟨89183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum767 (mem445 Elkies28.K28Z041.datum767 hm1) ⟨89184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum768 (mem445 Elkies28.K28Z041.datum768 hm2) ⟨89185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148536

namespace Row148537
local instance : Fact (Nat.Prime 1150229) := ⟨Elkies28.K28Z041.datum772.prime⟩
noncomputable def split : SplitData 1150229 where
  t0 := Elkies28.K28Z041.datum772.translatedRoot
  t1 := Elkies28.K28Z041.datum773.translatedRoot
  t2 := Elkies28.K28Z041.datum774.translatedRoot
  exponent := Elkies28.K28Z041.datum772.exponent
  root0 := Elkies28.K28Z041.datum772.root
  root1 := Elkies28.K28Z041.datum773.root
  root2 := Elkies28.K28Z041.datum774.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89189, by decide⟩ ⟨89190, by decide⟩ ⟨89191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148537) = [(89189, 2), (89190, 2), (89191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum772 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum773 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum774 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum772 (mem445 Elkies28.K28Z041.datum772 hm0) ⟨89189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum773 (mem445 Elkies28.K28Z041.datum773 hm1) ⟨89190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum774 (mem445 Elkies28.K28Z041.datum774 hm2) ⟨89191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148537

namespace Row148538
local instance : Fact (Nat.Prime 1150249) := ⟨Elkies28.K28Z041.datum775.prime⟩
noncomputable def split : SplitData 1150249 where
  t0 := Elkies28.K28Z041.datum775.translatedRoot
  t1 := Elkies28.K28Z041.datum776.translatedRoot
  t2 := Elkies28.K28Z041.datum777.translatedRoot
  exponent := Elkies28.K28Z041.datum775.exponent
  root0 := Elkies28.K28Z041.datum775.root
  root1 := Elkies28.K28Z041.datum776.root
  root2 := Elkies28.K28Z041.datum777.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89192, by decide⟩ ⟨89193, by decide⟩ ⟨89194, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148538) = [(89192, 2), (89193, 2), (89194, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum775 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum776 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum777 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum775 (mem445 Elkies28.K28Z041.datum775 hm0) ⟨89192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum776 (mem445 Elkies28.K28Z041.datum776 hm1) ⟨89193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum777 (mem445 Elkies28.K28Z041.datum777 hm2) ⟨89194, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148538

namespace Row148539
local instance : Fact (Nat.Prime 1150351) := ⟨Elkies28.K28Z041.datum779.prime⟩
noncomputable def split : SplitData 1150351 where
  t0 := Elkies28.K28Z041.datum779.translatedRoot
  t1 := Elkies28.K28Z041.datum780.translatedRoot
  t2 := Elkies28.K28Z041.datum781.translatedRoot
  exponent := Elkies28.K28Z041.datum779.exponent
  root0 := Elkies28.K28Z041.datum779.root
  root1 := Elkies28.K28Z041.datum780.root
  root2 := Elkies28.K28Z041.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89196, by decide⟩ ⟨89197, by decide⟩ ⟨89198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148539) = [(89196, 2), (89197, 2), (89198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum779 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum780 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum781 ∈ Elkies28.K28C445.rawData := by simp [Elkies28.K28C445.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum779 (mem445 Elkies28.K28Z041.datum779 hm0) ⟨89196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum780 (mem445 Elkies28.K28Z041.datum780 hm1) ⟨89197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum781 (mem445 Elkies28.K28Z041.datum781 hm2) ⟨89198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148539

namespace Row148540
local instance : Fact (Nat.Prime 1150411) := ⟨Elkies28.K28Z041.datum784.prime⟩
noncomputable def split : SplitData 1150411 where
  t0 := Elkies28.K28Z041.datum784.translatedRoot
  t1 := Elkies28.K28Z041.datum785.translatedRoot
  t2 := Elkies28.K28Z041.datum786.translatedRoot
  exponent := Elkies28.K28Z041.datum784.exponent
  root0 := Elkies28.K28Z041.datum784.root
  root1 := Elkies28.K28Z041.datum785.root
  root2 := Elkies28.K28Z041.datum786.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89201, by decide⟩ ⟨89202, by decide⟩ ⟨89203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148540) = [(89201, 2), (89202, 2), (89203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum784 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum785 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum786 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum784 (mem446 Elkies28.K28Z041.datum784 hm0) ⟨89201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum785 (mem446 Elkies28.K28Z041.datum785 hm1) ⟨89202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum786 (mem446 Elkies28.K28Z041.datum786 hm2) ⟨89203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148540

namespace Row148541
local instance : Fact (Nat.Prime 1150421) := ⟨Elkies28.K28Z041.datum788.prime⟩
noncomputable def split : SplitData 1150421 where
  t0 := Elkies28.K28Z041.datum788.translatedRoot
  t1 := Elkies28.K28Z041.datum789.translatedRoot
  t2 := Elkies28.K28Z041.datum790.translatedRoot
  exponent := Elkies28.K28Z041.datum788.exponent
  root0 := Elkies28.K28Z041.datum788.root
  root1 := Elkies28.K28Z041.datum789.root
  root2 := Elkies28.K28Z041.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89205, by decide⟩ ⟨89206, by decide⟩ ⟨89207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148541) = [(89205, 2), (89206, 2), (89207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum788 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum789 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum790 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum788 (mem446 Elkies28.K28Z041.datum788 hm0) ⟨89205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum789 (mem446 Elkies28.K28Z041.datum789 hm1) ⟨89206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum790 (mem446 Elkies28.K28Z041.datum790 hm2) ⟨89207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148541

namespace Row148542
local instance : Fact (Nat.Prime 1150447) := ⟨Elkies28.K28Z041.datum792.prime⟩
noncomputable def split : SplitData 1150447 where
  t0 := Elkies28.K28Z041.datum792.translatedRoot
  t1 := Elkies28.K28Z041.datum793.translatedRoot
  t2 := Elkies28.K28Z041.datum794.translatedRoot
  exponent := Elkies28.K28Z041.datum792.exponent
  root0 := Elkies28.K28Z041.datum792.root
  root1 := Elkies28.K28Z041.datum793.root
  root2 := Elkies28.K28Z041.datum794.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89209, by decide⟩ ⟨89210, by decide⟩ ⟨89211, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148542) = [(89209, 2), (89210, 2), (89211, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum792 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum793 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum794 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum792 (mem446 Elkies28.K28Z041.datum792 hm0) ⟨89209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum793 (mem446 Elkies28.K28Z041.datum793 hm1) ⟨89210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum794 (mem446 Elkies28.K28Z041.datum794 hm2) ⟨89211, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148542

namespace Row148543
local instance : Fact (Nat.Prime 1150631) := ⟨Elkies28.K28Z041.datum803.prime⟩
noncomputable def split : SplitData 1150631 where
  t0 := Elkies28.K28Z041.datum803.translatedRoot
  t1 := Elkies28.K28Z041.datum804.translatedRoot
  t2 := Elkies28.K28Z041.datum805.translatedRoot
  exponent := Elkies28.K28Z041.datum803.exponent
  root0 := Elkies28.K28Z041.datum803.root
  root1 := Elkies28.K28Z041.datum804.root
  root2 := Elkies28.K28Z041.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89220, by decide⟩ ⟨89221, by decide⟩ ⟨89222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148543) = [(89220, 2), (89221, 2), (89222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum803 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum804 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum805 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum803 (mem446 Elkies28.K28Z041.datum803 hm0) ⟨89220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum804 (mem446 Elkies28.K28Z041.datum804 hm1) ⟨89221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum805 (mem446 Elkies28.K28Z041.datum805 hm2) ⟨89222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148543

namespace Row148544
local instance : Fact (Nat.Prime 1150729) := ⟨Elkies28.K28Z041.datum809.prime⟩
noncomputable def split : SplitData 1150729 where
  t0 := Elkies28.K28Z041.datum809.translatedRoot
  t1 := Elkies28.K28Z041.datum810.translatedRoot
  t2 := Elkies28.K28Z041.datum811.translatedRoot
  exponent := Elkies28.K28Z041.datum809.exponent
  root0 := Elkies28.K28Z041.datum809.root
  root1 := Elkies28.K28Z041.datum810.root
  root2 := Elkies28.K28Z041.datum811.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89226, by decide⟩ ⟨89227, by decide⟩ ⟨89228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148544) = [(89226, 2), (89227, 2), (89228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum809 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum810 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum811 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum809 (mem446 Elkies28.K28Z041.datum809 hm0) ⟨89226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum810 (mem446 Elkies28.K28Z041.datum810 hm1) ⟨89227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum811 (mem446 Elkies28.K28Z041.datum811 hm2) ⟨89228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148544

namespace Row148545
local instance : Fact (Nat.Prime 1150741) := ⟨Elkies28.K28Z041.datum813.prime⟩
noncomputable def split : SplitData 1150741 where
  t0 := Elkies28.K28Z041.datum813.translatedRoot
  t1 := Elkies28.K28Z041.datum814.translatedRoot
  t2 := Elkies28.K28Z041.datum815.translatedRoot
  exponent := Elkies28.K28Z041.datum813.exponent
  root0 := Elkies28.K28Z041.datum813.root
  root1 := Elkies28.K28Z041.datum814.root
  root2 := Elkies28.K28Z041.datum815.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89230, by decide⟩ ⟨89231, by decide⟩ ⟨89232, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148545) = [(89230, 2), (89231, 2), (89232, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum813 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum814 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum815 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum813 (mem446 Elkies28.K28Z041.datum813 hm0) ⟨89230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum814 (mem446 Elkies28.K28Z041.datum814 hm1) ⟨89231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum815 (mem446 Elkies28.K28Z041.datum815 hm2) ⟨89232, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148545

namespace Row148546
local instance : Fact (Nat.Prime 1150757) := ⟨Elkies28.K28Z041.datum816.prime⟩
noncomputable def split : SplitData 1150757 where
  t0 := Elkies28.K28Z041.datum816.translatedRoot
  t1 := Elkies28.K28Z041.datum817.translatedRoot
  t2 := Elkies28.K28Z041.datum818.translatedRoot
  exponent := Elkies28.K28Z041.datum816.exponent
  root0 := Elkies28.K28Z041.datum816.root
  root1 := Elkies28.K28Z041.datum817.root
  root2 := Elkies28.K28Z041.datum818.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89233, by decide⟩ ⟨89234, by decide⟩ ⟨89235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148546) = [(89233, 2), (89234, 2), (89235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum816 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum817 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum818 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum816 (mem446 Elkies28.K28Z041.datum816 hm0) ⟨89233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum817 (mem446 Elkies28.K28Z041.datum817 hm1) ⟨89234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum818 (mem446 Elkies28.K28Z041.datum818 hm2) ⟨89235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148546

namespace Row148547
local instance : Fact (Nat.Prime 1150777) := ⟨Elkies28.K28Z041.datum821.prime⟩
noncomputable def split : SplitData 1150777 where
  t0 := Elkies28.K28Z041.datum821.translatedRoot
  t1 := Elkies28.K28Z041.datum822.translatedRoot
  t2 := Elkies28.K28Z041.datum823.translatedRoot
  exponent := Elkies28.K28Z041.datum821.exponent
  root0 := Elkies28.K28Z041.datum821.root
  root1 := Elkies28.K28Z041.datum822.root
  root2 := Elkies28.K28Z041.datum823.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨89238, by decide⟩ ⟨89239, by decide⟩ ⟨89240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148547) = [(89238, 2), (89239, 2), (89240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum821 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum822 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z041.datum823 ∈ Elkies28.K28C446.rawData := by simp [Elkies28.K28C446.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z041.datum821 (mem446 Elkies28.K28Z041.datum821 hm0) ⟨89238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum822 (mem446 Elkies28.K28Z041.datum822 hm1) ⟨89239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z041.datum823 (mem446 Elkies28.K28Z041.datum823 hm2) ⟨89240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148547

def part000 : List (Fin 149155) := [rowFin 148448, rowFin 148449, rowFin 148450, rowFin 148451, rowFin 148452, rowFin 148453, rowFin 148454, rowFin 148455, rowFin 148456, rowFin 148457]

def part001 : List (Fin 149155) := [rowFin 148458, rowFin 148459, rowFin 148460, rowFin 148461, rowFin 148462, rowFin 148463, rowFin 148464, rowFin 148465, rowFin 148466, rowFin 148467]

def part002 : List (Fin 149155) := [rowFin 148468, rowFin 148469, rowFin 148470, rowFin 148471, rowFin 148472, rowFin 148473, rowFin 148474, rowFin 148475, rowFin 148476, rowFin 148477]

def part003 : List (Fin 149155) := [rowFin 148478, rowFin 148479, rowFin 148480, rowFin 148481, rowFin 148482, rowFin 148483, rowFin 148484, rowFin 148485, rowFin 148486, rowFin 148487]

def part004 : List (Fin 149155) := [rowFin 148488, rowFin 148489, rowFin 148490, rowFin 148491, rowFin 148492, rowFin 148493, rowFin 148494, rowFin 148495, rowFin 148496, rowFin 148497]

def part005 : List (Fin 149155) := [rowFin 148498, rowFin 148499, rowFin 148500, rowFin 148501, rowFin 148502, rowFin 148503, rowFin 148504, rowFin 148505, rowFin 148506, rowFin 148507]

def part006 : List (Fin 149155) := [rowFin 148508, rowFin 148509, rowFin 148510, rowFin 148511, rowFin 148512, rowFin 148513, rowFin 148514, rowFin 148515, rowFin 148516, rowFin 148517]

def part007 : List (Fin 149155) := [rowFin 148518, rowFin 148519, rowFin 148520, rowFin 148521, rowFin 148522, rowFin 148523, rowFin 148524, rowFin 148525, rowFin 148526, rowFin 148527]

def part008 : List (Fin 149155) := [rowFin 148528, rowFin 148529, rowFin 148530, rowFin 148531, rowFin 148532, rowFin 148533, rowFin 148534, rowFin 148535, rowFin 148536, rowFin 148537]

def part009 : List (Fin 149155) := [rowFin 148538, rowFin 148539, rowFin 148540, rowFin 148541, rowFin 148542, rowFin 148543, rowFin 148544, rowFin 148545, rowFin 148546, rowFin 148547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148448.done (And.intro Row148449.done (And.intro Row148450.done (And.intro Row148451.done (And.intro Row148452.done (And.intro Row148453.done (And.intro Row148454.done (And.intro Row148455.done (And.intro Row148456.done (Row148457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148458.done (And.intro Row148459.done (And.intro Row148460.done (And.intro Row148461.done (And.intro Row148462.done (And.intro Row148463.done (And.intro Row148464.done (And.intro Row148465.done (And.intro Row148466.done (Row148467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148468.done (And.intro Row148469.done (And.intro Row148470.done (And.intro Row148471.done (And.intro Row148472.done (And.intro Row148473.done (And.intro Row148474.done (And.intro Row148475.done (And.intro Row148476.done (Row148477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148478.done (And.intro Row148479.done (And.intro Row148480.done (And.intro Row148481.done (And.intro Row148482.done (And.intro Row148483.done (And.intro Row148484.done (And.intro Row148485.done (And.intro Row148486.done (Row148487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148488.done (And.intro Row148489.done (And.intro Row148490.done (And.intro Row148491.done (And.intro Row148492.done (And.intro Row148493.done (And.intro Row148494.done (And.intro Row148495.done (And.intro Row148496.done (Row148497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148498.done (And.intro Row148499.done (And.intro Row148500.done (And.intro Row148501.done (And.intro Row148502.done (And.intro Row148503.done (And.intro Row148504.done (And.intro Row148505.done (And.intro Row148506.done (Row148507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148508.done (And.intro Row148509.done (And.intro Row148510.done (And.intro Row148511.done (And.intro Row148512.done (And.intro Row148513.done (And.intro Row148514.done (And.intro Row148515.done (And.intro Row148516.done (Row148517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148518.done (And.intro Row148519.done (And.intro Row148520.done (And.intro Row148521.done (And.intro Row148522.done (And.intro Row148523.done (And.intro Row148524.done (And.intro Row148525.done (And.intro Row148526.done (Row148527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148528.done (And.intro Row148529.done (And.intro Row148530.done (And.intro Row148531.done (And.intro Row148532.done (And.intro Row148533.done (And.intro Row148534.done (And.intro Row148535.done (And.intro Row148536.done (Row148537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148538.done (And.intro Row148539.done (And.intro Row148540.done (And.intro Row148541.done (And.intro Row148542.done (And.intro Row148543.done (And.intro Row148544.done (And.intro Row148545.done (And.intro Row148546.done (Row148547.done)))))))))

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
end Elkies28.ScalarShards.G149
