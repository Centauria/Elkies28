import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q065
import roots.K28Q066
import roots.K28Q067

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G074
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem218 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C218.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem219 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C219.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem220 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C220.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem221 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C221.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N027.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row140948
local instance : Fact (Nat.Prime 529691) := ⟨Elkies28.K28Q065.datum261.prime⟩
noncomputable def split : SplitData 529691 where
  t0 := Elkies28.K28Q065.datum261.translatedRoot
  t1 := Elkies28.K28Q065.datum262.translatedRoot
  t2 := Elkies28.K28Q065.datum263.translatedRoot
  exponent := Elkies28.K28Q065.datum261.exponent
  root0 := Elkies28.K28Q065.datum261.root
  root1 := Elkies28.K28Q065.datum262.root
  root2 := Elkies28.K28Q065.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140948)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43678, by decide⟩ ⟨43679, by decide⟩ ⟨43680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140948) = [(43678, 2), (43679, 2), (43680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum261 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum262 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum263 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum261 (mem218 Elkies28.K28Q065.datum261 hm0) ⟨43678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum262 (mem218 Elkies28.K28Q065.datum262 hm1) ⟨43679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum263 (mem218 Elkies28.K28Q065.datum263 hm2) ⟨43680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140948

namespace Row140949
local instance : Fact (Nat.Prime 529961) := ⟨Elkies28.K28Q065.datum274.prime⟩
noncomputable def split : SplitData 529961 where
  t0 := Elkies28.K28Q065.datum274.translatedRoot
  t1 := Elkies28.K28Q065.datum275.translatedRoot
  t2 := Elkies28.K28Q065.datum276.translatedRoot
  exponent := Elkies28.K28Q065.datum274.exponent
  root0 := Elkies28.K28Q065.datum274.root
  root1 := Elkies28.K28Q065.datum275.root
  root2 := Elkies28.K28Q065.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140949)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43691, by decide⟩ ⟨43692, by decide⟩ ⟨43693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140949) = [(43691, 2), (43692, 2), (43693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum274 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum275 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum276 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum274 (mem218 Elkies28.K28Q065.datum274 hm0) ⟨43691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum275 (mem218 Elkies28.K28Q065.datum275 hm1) ⟨43692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum276 (mem218 Elkies28.K28Q065.datum276 hm2) ⟨43693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140949

namespace Row140950
local instance : Fact (Nat.Prime 530021) := ⟨Elkies28.K28Q065.datum279.prime⟩
noncomputable def split : SplitData 530021 where
  t0 := Elkies28.K28Q065.datum279.translatedRoot
  t1 := Elkies28.K28Q065.datum280.translatedRoot
  t2 := Elkies28.K28Q065.datum281.translatedRoot
  exponent := Elkies28.K28Q065.datum279.exponent
  root0 := Elkies28.K28Q065.datum279.root
  root1 := Elkies28.K28Q065.datum280.root
  root2 := Elkies28.K28Q065.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140950)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43696, by decide⟩ ⟨43697, by decide⟩ ⟨43698, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140950) = [(43696, 2), (43697, 2), (43698, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum279 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum280 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum281 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum279 (mem218 Elkies28.K28Q065.datum279 hm0) ⟨43696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum280 (mem218 Elkies28.K28Q065.datum280 hm1) ⟨43697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum281 (mem218 Elkies28.K28Q065.datum281 hm2) ⟨43698, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140950

namespace Row140951
local instance : Fact (Nat.Prime 530129) := ⟨Elkies28.K28Q065.datum286.prime⟩
noncomputable def split : SplitData 530129 where
  t0 := Elkies28.K28Q065.datum286.translatedRoot
  t1 := Elkies28.K28Q065.datum287.translatedRoot
  t2 := Elkies28.K28Q065.datum288.translatedRoot
  exponent := Elkies28.K28Q065.datum286.exponent
  root0 := Elkies28.K28Q065.datum286.root
  root1 := Elkies28.K28Q065.datum287.root
  root2 := Elkies28.K28Q065.datum288.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140951)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43703, by decide⟩ ⟨43704, by decide⟩ ⟨43705, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140951) = [(43703, 2), (43704, 2), (43705, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum286 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum287 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum288 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum286 (mem218 Elkies28.K28Q065.datum286 hm0) ⟨43703, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum287 (mem218 Elkies28.K28Q065.datum287 hm1) ⟨43704, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum288 (mem218 Elkies28.K28Q065.datum288 hm2) ⟨43705, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140951

namespace Row140952
local instance : Fact (Nat.Prime 530137) := ⟨Elkies28.K28Q065.datum289.prime⟩
noncomputable def split : SplitData 530137 where
  t0 := Elkies28.K28Q065.datum289.translatedRoot
  t1 := Elkies28.K28Q065.datum290.translatedRoot
  t2 := Elkies28.K28Q065.datum291.translatedRoot
  exponent := Elkies28.K28Q065.datum289.exponent
  root0 := Elkies28.K28Q065.datum289.root
  root1 := Elkies28.K28Q065.datum290.root
  root2 := Elkies28.K28Q065.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140952)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43706, by decide⟩ ⟨43707, by decide⟩ ⟨43708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140952) = [(43706, 2), (43707, 2), (43708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum289 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum290 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum291 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum289 (mem218 Elkies28.K28Q065.datum289 hm0) ⟨43706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum290 (mem218 Elkies28.K28Q065.datum290 hm1) ⟨43707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum291 (mem218 Elkies28.K28Q065.datum291 hm2) ⟨43708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140952

namespace Row140953
local instance : Fact (Nat.Prime 530143) := ⟨Elkies28.K28Q065.datum292.prime⟩
noncomputable def split : SplitData 530143 where
  t0 := Elkies28.K28Q065.datum292.translatedRoot
  t1 := Elkies28.K28Q065.datum293.translatedRoot
  t2 := Elkies28.K28Q065.datum294.translatedRoot
  exponent := Elkies28.K28Q065.datum292.exponent
  root0 := Elkies28.K28Q065.datum292.root
  root1 := Elkies28.K28Q065.datum293.root
  root2 := Elkies28.K28Q065.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140953)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43709, by decide⟩ ⟨43710, by decide⟩ ⟨43711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140953) = [(43709, 2), (43710, 2), (43711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum292 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum293 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum294 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum292 (mem218 Elkies28.K28Q065.datum292 hm0) ⟨43709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum293 (mem218 Elkies28.K28Q065.datum293 hm1) ⟨43710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum294 (mem218 Elkies28.K28Q065.datum294 hm2) ⟨43711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140953

namespace Row140954
local instance : Fact (Nat.Prime 530261) := ⟨Elkies28.K28Q065.datum299.prime⟩
noncomputable def split : SplitData 530261 where
  t0 := Elkies28.K28Q065.datum299.translatedRoot
  t1 := Elkies28.K28Q065.datum300.translatedRoot
  t2 := Elkies28.K28Q065.datum301.translatedRoot
  exponent := Elkies28.K28Q065.datum299.exponent
  root0 := Elkies28.K28Q065.datum299.root
  root1 := Elkies28.K28Q065.datum300.root
  root2 := Elkies28.K28Q065.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140954)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43716, by decide⟩ ⟨43717, by decide⟩ ⟨43718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140954) = [(43716, 2), (43717, 2), (43718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum299 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum300 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum301 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum299 (mem218 Elkies28.K28Q065.datum299 hm0) ⟨43716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum300 (mem218 Elkies28.K28Q065.datum300 hm1) ⟨43717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum301 (mem218 Elkies28.K28Q065.datum301 hm2) ⟨43718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140954

namespace Row140955
local instance : Fact (Nat.Prime 530303) := ⟨Elkies28.K28Q065.datum304.prime⟩
noncomputable def split : SplitData 530303 where
  t0 := Elkies28.K28Q065.datum304.translatedRoot
  t1 := Elkies28.K28Q065.datum305.translatedRoot
  t2 := Elkies28.K28Q065.datum306.translatedRoot
  exponent := Elkies28.K28Q065.datum304.exponent
  root0 := Elkies28.K28Q065.datum304.root
  root1 := Elkies28.K28Q065.datum305.root
  root2 := Elkies28.K28Q065.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140955)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43721, by decide⟩ ⟨43722, by decide⟩ ⟨43723, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140955) = [(43721, 2), (43722, 2), (43723, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum304 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum305 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum306 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum304 (mem218 Elkies28.K28Q065.datum304 hm0) ⟨43721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum305 (mem218 Elkies28.K28Q065.datum305 hm1) ⟨43722, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum306 (mem218 Elkies28.K28Q065.datum306 hm2) ⟨43723, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140955

namespace Row140956
local instance : Fact (Nat.Prime 530353) := ⟨Elkies28.K28Q065.datum309.prime⟩
noncomputable def split : SplitData 530353 where
  t0 := Elkies28.K28Q065.datum309.translatedRoot
  t1 := Elkies28.K28Q065.datum310.translatedRoot
  t2 := Elkies28.K28Q065.datum311.translatedRoot
  exponent := Elkies28.K28Q065.datum309.exponent
  root0 := Elkies28.K28Q065.datum309.root
  root1 := Elkies28.K28Q065.datum310.root
  root2 := Elkies28.K28Q065.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140956)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43726, by decide⟩ ⟨43727, by decide⟩ ⟨43728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140956) = [(43726, 2), (43727, 2), (43728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum309 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum310 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum311 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum309 (mem218 Elkies28.K28Q065.datum309 hm0) ⟨43726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum310 (mem218 Elkies28.K28Q065.datum310 hm1) ⟨43727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum311 (mem218 Elkies28.K28Q065.datum311 hm2) ⟨43728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140956

namespace Row140957
local instance : Fact (Nat.Prime 530507) := ⟨Elkies28.K28Q065.datum317.prime⟩
noncomputable def split : SplitData 530507 where
  t0 := Elkies28.K28Q065.datum317.translatedRoot
  t1 := Elkies28.K28Q065.datum318.translatedRoot
  t2 := Elkies28.K28Q065.datum319.translatedRoot
  exponent := Elkies28.K28Q065.datum317.exponent
  root0 := Elkies28.K28Q065.datum317.root
  root1 := Elkies28.K28Q065.datum318.root
  root2 := Elkies28.K28Q065.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140957)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43734, by decide⟩ ⟨43735, by decide⟩ ⟨43736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140957) = [(43734, 2), (43735, 2), (43736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum317 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum318 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum319 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum317 (mem218 Elkies28.K28Q065.datum317 hm0) ⟨43734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum318 (mem218 Elkies28.K28Q065.datum318 hm1) ⟨43735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum319 (mem218 Elkies28.K28Q065.datum319 hm2) ⟨43736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140957

namespace Row140958
local instance : Fact (Nat.Prime 530539) := ⟨Elkies28.K28Q065.datum323.prime⟩
noncomputable def split : SplitData 530539 where
  t0 := Elkies28.K28Q065.datum323.translatedRoot
  t1 := Elkies28.K28Q065.datum324.translatedRoot
  t2 := Elkies28.K28Q065.datum325.translatedRoot
  exponent := Elkies28.K28Q065.datum323.exponent
  root0 := Elkies28.K28Q065.datum323.root
  root1 := Elkies28.K28Q065.datum324.root
  root2 := Elkies28.K28Q065.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140958)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43740, by decide⟩ ⟨43741, by decide⟩ ⟨43742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140958) = [(43740, 2), (43741, 2), (43742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum323 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum324 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum325 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum323 (mem218 Elkies28.K28Q065.datum323 hm0) ⟨43740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum324 (mem218 Elkies28.K28Q065.datum324 hm1) ⟨43741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum325 (mem218 Elkies28.K28Q065.datum325 hm2) ⟨43742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140958

namespace Row140959
local instance : Fact (Nat.Prime 530609) := ⟨Elkies28.K28Q065.datum330.prime⟩
noncomputable def split : SplitData 530609 where
  t0 := Elkies28.K28Q065.datum330.translatedRoot
  t1 := Elkies28.K28Q065.datum331.translatedRoot
  t2 := Elkies28.K28Q065.datum332.translatedRoot
  exponent := Elkies28.K28Q065.datum330.exponent
  root0 := Elkies28.K28Q065.datum330.root
  root1 := Elkies28.K28Q065.datum331.root
  root2 := Elkies28.K28Q065.datum332.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140959)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43747, by decide⟩ ⟨43748, by decide⟩ ⟨43749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140959) = [(43747, 2), (43748, 2), (43749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum330 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum331 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum332 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum330 (mem218 Elkies28.K28Q065.datum330 hm0) ⟨43747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum331 (mem218 Elkies28.K28Q065.datum331 hm1) ⟨43748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum332 (mem218 Elkies28.K28Q065.datum332 hm2) ⟨43749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140959

namespace Row140960
local instance : Fact (Nat.Prime 530693) := ⟨Elkies28.K28Q065.datum336.prime⟩
noncomputable def split : SplitData 530693 where
  t0 := Elkies28.K28Q065.datum336.translatedRoot
  t1 := Elkies28.K28Q065.datum337.translatedRoot
  t2 := Elkies28.K28Q065.datum338.translatedRoot
  exponent := Elkies28.K28Q065.datum336.exponent
  root0 := Elkies28.K28Q065.datum336.root
  root1 := Elkies28.K28Q065.datum337.root
  root2 := Elkies28.K28Q065.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140960)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43753, by decide⟩ ⟨43754, by decide⟩ ⟨43755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140960) = [(43753, 2), (43754, 2), (43755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum336 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum337 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum338 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum336 (mem218 Elkies28.K28Q065.datum336 hm0) ⟨43753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum337 (mem218 Elkies28.K28Q065.datum337 hm1) ⟨43754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum338 (mem218 Elkies28.K28Q065.datum338 hm2) ⟨43755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140960

namespace Row140961
local instance : Fact (Nat.Prime 530701) := ⟨Elkies28.K28Q065.datum339.prime⟩
noncomputable def split : SplitData 530701 where
  t0 := Elkies28.K28Q065.datum339.translatedRoot
  t1 := Elkies28.K28Q065.datum340.translatedRoot
  t2 := Elkies28.K28Q065.datum341.translatedRoot
  exponent := Elkies28.K28Q065.datum339.exponent
  root0 := Elkies28.K28Q065.datum339.root
  root1 := Elkies28.K28Q065.datum340.root
  root2 := Elkies28.K28Q065.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140961)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43756, by decide⟩ ⟨43757, by decide⟩ ⟨43758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140961) = [(43756, 2), (43757, 2), (43758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum339 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum340 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum341 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum339 (mem218 Elkies28.K28Q065.datum339 hm0) ⟨43756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum340 (mem218 Elkies28.K28Q065.datum340 hm1) ⟨43757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum341 (mem218 Elkies28.K28Q065.datum341 hm2) ⟨43758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140961

namespace Row140962
local instance : Fact (Nat.Prime 530741) := ⟨Elkies28.K28Q065.datum343.prime⟩
noncomputable def split : SplitData 530741 where
  t0 := Elkies28.K28Q065.datum343.translatedRoot
  t1 := Elkies28.K28Q065.datum344.translatedRoot
  t2 := Elkies28.K28Q065.datum345.translatedRoot
  exponent := Elkies28.K28Q065.datum343.exponent
  root0 := Elkies28.K28Q065.datum343.root
  root1 := Elkies28.K28Q065.datum344.root
  root2 := Elkies28.K28Q065.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140962)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43760, by decide⟩ ⟨43761, by decide⟩ ⟨43762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140962) = [(43760, 2), (43761, 2), (43762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum343 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum344 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum345 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum343 (mem218 Elkies28.K28Q065.datum343 hm0) ⟨43760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum344 (mem218 Elkies28.K28Q065.datum344 hm1) ⟨43761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum345 (mem218 Elkies28.K28Q065.datum345 hm2) ⟨43762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140962

namespace Row140963
local instance : Fact (Nat.Prime 530861) := ⟨Elkies28.K28Q065.datum352.prime⟩
noncomputable def split : SplitData 530861 where
  t0 := Elkies28.K28Q065.datum352.translatedRoot
  t1 := Elkies28.K28Q065.datum353.translatedRoot
  t2 := Elkies28.K28Q065.datum354.translatedRoot
  exponent := Elkies28.K28Q065.datum352.exponent
  root0 := Elkies28.K28Q065.datum352.root
  root1 := Elkies28.K28Q065.datum353.root
  root2 := Elkies28.K28Q065.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140963)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43769, by decide⟩ ⟨43770, by decide⟩ ⟨43771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140963) = [(43769, 2), (43770, 2), (43771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum352 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum353 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum354 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum352 (mem218 Elkies28.K28Q065.datum352 hm0) ⟨43769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum353 (mem218 Elkies28.K28Q065.datum353 hm1) ⟨43770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum354 (mem218 Elkies28.K28Q065.datum354 hm2) ⟨43771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140963

namespace Row140964
local instance : Fact (Nat.Prime 530911) := ⟨Elkies28.K28Q065.datum355.prime⟩
noncomputable def split : SplitData 530911 where
  t0 := Elkies28.K28Q065.datum355.translatedRoot
  t1 := Elkies28.K28Q065.datum356.translatedRoot
  t2 := Elkies28.K28Q065.datum357.translatedRoot
  exponent := Elkies28.K28Q065.datum355.exponent
  root0 := Elkies28.K28Q065.datum355.root
  root1 := Elkies28.K28Q065.datum356.root
  root2 := Elkies28.K28Q065.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140964)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43772, by decide⟩ ⟨43773, by decide⟩ ⟨43774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140964) = [(43772, 2), (43773, 2), (43774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum355 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum356 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum357 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum355 (mem218 Elkies28.K28Q065.datum355 hm0) ⟨43772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum356 (mem218 Elkies28.K28Q065.datum356 hm1) ⟨43773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum357 (mem218 Elkies28.K28Q065.datum357 hm2) ⟨43774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140964

namespace Row140965
local instance : Fact (Nat.Prime 531121) := ⟨Elkies28.K28Q065.datum363.prime⟩
noncomputable def split : SplitData 531121 where
  t0 := Elkies28.K28Q065.datum363.translatedRoot
  t1 := Elkies28.K28Q065.datum364.translatedRoot
  t2 := Elkies28.K28Q065.datum365.translatedRoot
  exponent := Elkies28.K28Q065.datum363.exponent
  root0 := Elkies28.K28Q065.datum363.root
  root1 := Elkies28.K28Q065.datum364.root
  root2 := Elkies28.K28Q065.datum365.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140965)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43780, by decide⟩ ⟨43781, by decide⟩ ⟨43782, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140965) = [(43780, 2), (43781, 2), (43782, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum363 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum364 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum365 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum363 (mem218 Elkies28.K28Q065.datum363 hm0) ⟨43780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum364 (mem218 Elkies28.K28Q065.datum364 hm1) ⟨43781, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum365 (mem218 Elkies28.K28Q065.datum365 hm2) ⟨43782, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140965

namespace Row140966
local instance : Fact (Nat.Prime 531163) := ⟨Elkies28.K28Q065.datum368.prime⟩
noncomputable def split : SplitData 531163 where
  t0 := Elkies28.K28Q065.datum368.translatedRoot
  t1 := Elkies28.K28Q065.datum369.translatedRoot
  t2 := Elkies28.K28Q065.datum370.translatedRoot
  exponent := Elkies28.K28Q065.datum368.exponent
  root0 := Elkies28.K28Q065.datum368.root
  root1 := Elkies28.K28Q065.datum369.root
  root2 := Elkies28.K28Q065.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140966)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43785, by decide⟩ ⟨43786, by decide⟩ ⟨43787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140966) = [(43785, 2), (43786, 2), (43787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum368 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum369 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum370 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum368 (mem218 Elkies28.K28Q065.datum368 hm0) ⟨43785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum369 (mem218 Elkies28.K28Q065.datum369 hm1) ⟨43786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum370 (mem218 Elkies28.K28Q065.datum370 hm2) ⟨43787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140966

namespace Row140967
local instance : Fact (Nat.Prime 531169) := ⟨Elkies28.K28Q065.datum371.prime⟩
noncomputable def split : SplitData 531169 where
  t0 := Elkies28.K28Q065.datum371.translatedRoot
  t1 := Elkies28.K28Q065.datum372.translatedRoot
  t2 := Elkies28.K28Q065.datum373.translatedRoot
  exponent := Elkies28.K28Q065.datum371.exponent
  root0 := Elkies28.K28Q065.datum371.root
  root1 := Elkies28.K28Q065.datum372.root
  root2 := Elkies28.K28Q065.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140967)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43788, by decide⟩ ⟨43789, by decide⟩ ⟨43790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140967) = [(43788, 2), (43789, 2), (43790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum371 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum372 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum373 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum371 (mem218 Elkies28.K28Q065.datum371 hm0) ⟨43788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum372 (mem218 Elkies28.K28Q065.datum372 hm1) ⟨43789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum373 (mem218 Elkies28.K28Q065.datum373 hm2) ⟨43790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140967

namespace Row140968
local instance : Fact (Nat.Prime 531173) := ⟨Elkies28.K28Q065.datum374.prime⟩
noncomputable def split : SplitData 531173 where
  t0 := Elkies28.K28Q065.datum374.translatedRoot
  t1 := Elkies28.K28Q065.datum375.translatedRoot
  t2 := Elkies28.K28Q065.datum376.translatedRoot
  exponent := Elkies28.K28Q065.datum374.exponent
  root0 := Elkies28.K28Q065.datum374.root
  root1 := Elkies28.K28Q065.datum375.root
  root2 := Elkies28.K28Q065.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140968)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43791, by decide⟩ ⟨43792, by decide⟩ ⟨43793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140968) = [(43791, 2), (43792, 2), (43793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum374 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum375 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum376 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum374 (mem218 Elkies28.K28Q065.datum374 hm0) ⟨43791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum375 (mem218 Elkies28.K28Q065.datum375 hm1) ⟨43792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum376 (mem218 Elkies28.K28Q065.datum376 hm2) ⟨43793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140968

namespace Row140969
local instance : Fact (Nat.Prime 531263) := ⟨Elkies28.K28Q065.datum382.prime⟩
noncomputable def split : SplitData 531263 where
  t0 := Elkies28.K28Q065.datum382.translatedRoot
  t1 := Elkies28.K28Q065.datum383.translatedRoot
  t2 := Elkies28.K28Q065.datum384.translatedRoot
  exponent := Elkies28.K28Q065.datum382.exponent
  root0 := Elkies28.K28Q065.datum382.root
  root1 := Elkies28.K28Q065.datum383.root
  root2 := Elkies28.K28Q065.datum384.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140969)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43799, by decide⟩ ⟨43800, by decide⟩ ⟨43801, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140969) = [(43799, 2), (43800, 2), (43801, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum382 ∈ Elkies28.K28C218.rawData := by simp [Elkies28.K28C218.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum383 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum384 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum382 (mem218 Elkies28.K28Q065.datum382 hm0) ⟨43799, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum383 (mem219 Elkies28.K28Q065.datum383 hm1) ⟨43800, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum384 (mem219 Elkies28.K28Q065.datum384 hm2) ⟨43801, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140969

namespace Row140970
local instance : Fact (Nat.Prime 531331) := ⟨Elkies28.K28Q065.datum388.prime⟩
noncomputable def split : SplitData 531331 where
  t0 := Elkies28.K28Q065.datum388.translatedRoot
  t1 := Elkies28.K28Q065.datum389.translatedRoot
  t2 := Elkies28.K28Q065.datum390.translatedRoot
  exponent := Elkies28.K28Q065.datum388.exponent
  root0 := Elkies28.K28Q065.datum388.root
  root1 := Elkies28.K28Q065.datum389.root
  root2 := Elkies28.K28Q065.datum390.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140970)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43805, by decide⟩ ⟨43806, by decide⟩ ⟨43807, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140970) = [(43805, 2), (43806, 2), (43807, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum388 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum389 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum390 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum388 (mem219 Elkies28.K28Q065.datum388 hm0) ⟨43805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum389 (mem219 Elkies28.K28Q065.datum389 hm1) ⟨43806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum390 (mem219 Elkies28.K28Q065.datum390 hm2) ⟨43807, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140970

namespace Row140971
local instance : Fact (Nat.Prime 531337) := ⟨Elkies28.K28Q065.datum391.prime⟩
noncomputable def split : SplitData 531337 where
  t0 := Elkies28.K28Q065.datum391.translatedRoot
  t1 := Elkies28.K28Q065.datum392.translatedRoot
  t2 := Elkies28.K28Q065.datum393.translatedRoot
  exponent := Elkies28.K28Q065.datum391.exponent
  root0 := Elkies28.K28Q065.datum391.root
  root1 := Elkies28.K28Q065.datum392.root
  root2 := Elkies28.K28Q065.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140971)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43808, by decide⟩ ⟨43809, by decide⟩ ⟨43810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140971) = [(43808, 2), (43809, 2), (43810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum391 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum392 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q065.datum393 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q065.datum391 (mem219 Elkies28.K28Q065.datum391 hm0) ⟨43808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum392 (mem219 Elkies28.K28Q065.datum392 hm1) ⟨43809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q065.datum393 (mem219 Elkies28.K28Q065.datum393 hm2) ⟨43810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140971

namespace Row140972
local instance : Fact (Nat.Prime 531551) := ⟨Elkies28.K28Q066.datum001.prime⟩
noncomputable def split : SplitData 531551 where
  t0 := Elkies28.K28Q066.datum001.translatedRoot
  t1 := Elkies28.K28Q066.datum002.translatedRoot
  t2 := Elkies28.K28Q066.datum003.translatedRoot
  exponent := Elkies28.K28Q066.datum001.exponent
  root0 := Elkies28.K28Q066.datum001.root
  root1 := Elkies28.K28Q066.datum002.root
  root2 := Elkies28.K28Q066.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140972)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43818, by decide⟩ ⟨43819, by decide⟩ ⟨43820, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140972) = [(43818, 2), (43819, 2), (43820, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum001 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum002 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum003 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum001 (mem219 Elkies28.K28Q066.datum001 hm0) ⟨43818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum002 (mem219 Elkies28.K28Q066.datum002 hm1) ⟨43819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum003 (mem219 Elkies28.K28Q066.datum003 hm2) ⟨43820, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140972

namespace Row140973
local instance : Fact (Nat.Prime 531613) := ⟨Elkies28.K28Q066.datum006.prime⟩
noncomputable def split : SplitData 531613 where
  t0 := Elkies28.K28Q066.datum006.translatedRoot
  t1 := Elkies28.K28Q066.datum007.translatedRoot
  t2 := Elkies28.K28Q066.datum008.translatedRoot
  exponent := Elkies28.K28Q066.datum006.exponent
  root0 := Elkies28.K28Q066.datum006.root
  root1 := Elkies28.K28Q066.datum007.root
  root2 := Elkies28.K28Q066.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140973)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43823, by decide⟩ ⟨43824, by decide⟩ ⟨43825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140973) = [(43823, 2), (43824, 2), (43825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum006 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum007 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum008 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum006 (mem219 Elkies28.K28Q066.datum006 hm0) ⟨43823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum007 (mem219 Elkies28.K28Q066.datum007 hm1) ⟨43824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum008 (mem219 Elkies28.K28Q066.datum008 hm2) ⟨43825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140973

namespace Row140974
local instance : Fact (Nat.Prime 531673) := ⟨Elkies28.K28Q066.datum011.prime⟩
noncomputable def split : SplitData 531673 where
  t0 := Elkies28.K28Q066.datum011.translatedRoot
  t1 := Elkies28.K28Q066.datum012.translatedRoot
  t2 := Elkies28.K28Q066.datum013.translatedRoot
  exponent := Elkies28.K28Q066.datum011.exponent
  root0 := Elkies28.K28Q066.datum011.root
  root1 := Elkies28.K28Q066.datum012.root
  root2 := Elkies28.K28Q066.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140974)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43828, by decide⟩ ⟨43829, by decide⟩ ⟨43830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140974) = [(43828, 2), (43829, 2), (43830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum011 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum012 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum013 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum011 (mem219 Elkies28.K28Q066.datum011 hm0) ⟨43828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum012 (mem219 Elkies28.K28Q066.datum012 hm1) ⟨43829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum013 (mem219 Elkies28.K28Q066.datum013 hm2) ⟨43830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140974

namespace Row140975
local instance : Fact (Nat.Prime 531689) := ⟨Elkies28.K28Q066.datum014.prime⟩
noncomputable def split : SplitData 531689 where
  t0 := Elkies28.K28Q066.datum014.translatedRoot
  t1 := Elkies28.K28Q066.datum015.translatedRoot
  t2 := Elkies28.K28Q066.datum016.translatedRoot
  exponent := Elkies28.K28Q066.datum014.exponent
  root0 := Elkies28.K28Q066.datum014.root
  root1 := Elkies28.K28Q066.datum015.root
  root2 := Elkies28.K28Q066.datum016.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140975)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43831, by decide⟩ ⟨43832, by decide⟩ ⟨43833, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140975) = [(43831, 2), (43832, 2), (43833, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum014 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum015 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum016 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum014 (mem219 Elkies28.K28Q066.datum014 hm0) ⟨43831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum015 (mem219 Elkies28.K28Q066.datum015 hm1) ⟨43832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum016 (mem219 Elkies28.K28Q066.datum016 hm2) ⟨43833, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140975

namespace Row140976
local instance : Fact (Nat.Prime 531857) := ⟨Elkies28.K28Q066.datum021.prime⟩
noncomputable def split : SplitData 531857 where
  t0 := Elkies28.K28Q066.datum021.translatedRoot
  t1 := Elkies28.K28Q066.datum022.translatedRoot
  t2 := Elkies28.K28Q066.datum023.translatedRoot
  exponent := Elkies28.K28Q066.datum021.exponent
  root0 := Elkies28.K28Q066.datum021.root
  root1 := Elkies28.K28Q066.datum022.root
  root2 := Elkies28.K28Q066.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140976)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43838, by decide⟩ ⟨43839, by decide⟩ ⟨43840, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140976) = [(43838, 2), (43839, 2), (43840, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum021 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum022 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum023 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum021 (mem219 Elkies28.K28Q066.datum021 hm0) ⟨43838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum022 (mem219 Elkies28.K28Q066.datum022 hm1) ⟨43839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum023 (mem219 Elkies28.K28Q066.datum023 hm2) ⟨43840, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140976

namespace Row140977
local instance : Fact (Nat.Prime 531863) := ⟨Elkies28.K28Q066.datum024.prime⟩
noncomputable def split : SplitData 531863 where
  t0 := Elkies28.K28Q066.datum024.translatedRoot
  t1 := Elkies28.K28Q066.datum025.translatedRoot
  t2 := Elkies28.K28Q066.datum026.translatedRoot
  exponent := Elkies28.K28Q066.datum024.exponent
  root0 := Elkies28.K28Q066.datum024.root
  root1 := Elkies28.K28Q066.datum025.root
  root2 := Elkies28.K28Q066.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140977)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43841, by decide⟩ ⟨43842, by decide⟩ ⟨43843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140977) = [(43841, 2), (43842, 2), (43843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum024 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum025 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum026 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum024 (mem219 Elkies28.K28Q066.datum024 hm0) ⟨43841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum025 (mem219 Elkies28.K28Q066.datum025 hm1) ⟨43842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum026 (mem219 Elkies28.K28Q066.datum026 hm2) ⟨43843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140977

namespace Row140978
local instance : Fact (Nat.Prime 532033) := ⟨Elkies28.K28Q066.datum037.prime⟩
noncomputable def split : SplitData 532033 where
  t0 := Elkies28.K28Q066.datum037.translatedRoot
  t1 := Elkies28.K28Q066.datum038.translatedRoot
  t2 := Elkies28.K28Q066.datum039.translatedRoot
  exponent := Elkies28.K28Q066.datum037.exponent
  root0 := Elkies28.K28Q066.datum037.root
  root1 := Elkies28.K28Q066.datum038.root
  root2 := Elkies28.K28Q066.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140978)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43854, by decide⟩ ⟨43855, by decide⟩ ⟨43856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140978) = [(43854, 2), (43855, 2), (43856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum037 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum038 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum039 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum037 (mem219 Elkies28.K28Q066.datum037 hm0) ⟨43854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum038 (mem219 Elkies28.K28Q066.datum038 hm1) ⟨43855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum039 (mem219 Elkies28.K28Q066.datum039 hm2) ⟨43856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140978

namespace Row140979
local instance : Fact (Nat.Prime 532061) := ⟨Elkies28.K28Q066.datum040.prime⟩
noncomputable def split : SplitData 532061 where
  t0 := Elkies28.K28Q066.datum040.translatedRoot
  t1 := Elkies28.K28Q066.datum041.translatedRoot
  t2 := Elkies28.K28Q066.datum042.translatedRoot
  exponent := Elkies28.K28Q066.datum040.exponent
  root0 := Elkies28.K28Q066.datum040.root
  root1 := Elkies28.K28Q066.datum041.root
  root2 := Elkies28.K28Q066.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140979)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43857, by decide⟩ ⟨43858, by decide⟩ ⟨43859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140979) = [(43857, 2), (43858, 2), (43859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum040 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum041 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum042 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum040 (mem219 Elkies28.K28Q066.datum040 hm0) ⟨43857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum041 (mem219 Elkies28.K28Q066.datum041 hm1) ⟨43858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum042 (mem219 Elkies28.K28Q066.datum042 hm2) ⟨43859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140979

namespace Row140980
local instance : Fact (Nat.Prime 532099) := ⟨Elkies28.K28Q066.datum045.prime⟩
noncomputable def split : SplitData 532099 where
  t0 := Elkies28.K28Q066.datum045.translatedRoot
  t1 := Elkies28.K28Q066.datum046.translatedRoot
  t2 := Elkies28.K28Q066.datum047.translatedRoot
  exponent := Elkies28.K28Q066.datum045.exponent
  root0 := Elkies28.K28Q066.datum045.root
  root1 := Elkies28.K28Q066.datum046.root
  root2 := Elkies28.K28Q066.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140980)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43862, by decide⟩ ⟨43863, by decide⟩ ⟨43864, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140980) = [(43862, 2), (43863, 2), (43864, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum045 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum046 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum047 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum045 (mem219 Elkies28.K28Q066.datum045 hm0) ⟨43862, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum046 (mem219 Elkies28.K28Q066.datum046 hm1) ⟨43863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum047 (mem219 Elkies28.K28Q066.datum047 hm2) ⟨43864, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140980

namespace Row140981
local instance : Fact (Nat.Prime 532163) := ⟨Elkies28.K28Q066.datum049.prime⟩
noncomputable def split : SplitData 532163 where
  t0 := Elkies28.K28Q066.datum049.translatedRoot
  t1 := Elkies28.K28Q066.datum050.translatedRoot
  t2 := Elkies28.K28Q066.datum051.translatedRoot
  exponent := Elkies28.K28Q066.datum049.exponent
  root0 := Elkies28.K28Q066.datum049.root
  root1 := Elkies28.K28Q066.datum050.root
  root2 := Elkies28.K28Q066.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140981)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43866, by decide⟩ ⟨43867, by decide⟩ ⟨43868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140981) = [(43866, 2), (43867, 2), (43868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum049 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum050 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum051 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum049 (mem219 Elkies28.K28Q066.datum049 hm0) ⟨43866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum050 (mem219 Elkies28.K28Q066.datum050 hm1) ⟨43867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum051 (mem219 Elkies28.K28Q066.datum051 hm2) ⟨43868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140981

namespace Row140982
local instance : Fact (Nat.Prime 532261) := ⟨Elkies28.K28Q066.datum056.prime⟩
noncomputable def split : SplitData 532261 where
  t0 := Elkies28.K28Q066.datum056.translatedRoot
  t1 := Elkies28.K28Q066.datum057.translatedRoot
  t2 := Elkies28.K28Q066.datum058.translatedRoot
  exponent := Elkies28.K28Q066.datum056.exponent
  root0 := Elkies28.K28Q066.datum056.root
  root1 := Elkies28.K28Q066.datum057.root
  root2 := Elkies28.K28Q066.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140982)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43873, by decide⟩ ⟨43874, by decide⟩ ⟨43875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140982) = [(43873, 2), (43874, 2), (43875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum056 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum057 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum058 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum056 (mem219 Elkies28.K28Q066.datum056 hm0) ⟨43873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum057 (mem219 Elkies28.K28Q066.datum057 hm1) ⟨43874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum058 (mem219 Elkies28.K28Q066.datum058 hm2) ⟨43875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140982

namespace Row140983
local instance : Fact (Nat.Prime 532313) := ⟨Elkies28.K28Q066.datum061.prime⟩
noncomputable def split : SplitData 532313 where
  t0 := Elkies28.K28Q066.datum061.translatedRoot
  t1 := Elkies28.K28Q066.datum062.translatedRoot
  t2 := Elkies28.K28Q066.datum063.translatedRoot
  exponent := Elkies28.K28Q066.datum061.exponent
  root0 := Elkies28.K28Q066.datum061.root
  root1 := Elkies28.K28Q066.datum062.root
  root2 := Elkies28.K28Q066.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140983)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43878, by decide⟩ ⟨43879, by decide⟩ ⟨43880, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140983) = [(43878, 2), (43879, 2), (43880, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum061 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum062 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum063 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum061 (mem219 Elkies28.K28Q066.datum061 hm0) ⟨43878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum062 (mem219 Elkies28.K28Q066.datum062 hm1) ⟨43879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum063 (mem219 Elkies28.K28Q066.datum063 hm2) ⟨43880, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140983

namespace Row140984
local instance : Fact (Nat.Prime 532327) := ⟨Elkies28.K28Q066.datum064.prime⟩
noncomputable def split : SplitData 532327 where
  t0 := Elkies28.K28Q066.datum064.translatedRoot
  t1 := Elkies28.K28Q066.datum065.translatedRoot
  t2 := Elkies28.K28Q066.datum066.translatedRoot
  exponent := Elkies28.K28Q066.datum064.exponent
  root0 := Elkies28.K28Q066.datum064.root
  root1 := Elkies28.K28Q066.datum065.root
  root2 := Elkies28.K28Q066.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140984)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43881, by decide⟩ ⟨43882, by decide⟩ ⟨43883, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140984) = [(43881, 2), (43882, 2), (43883, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum064 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum065 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum066 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum064 (mem219 Elkies28.K28Q066.datum064 hm0) ⟨43881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum065 (mem219 Elkies28.K28Q066.datum065 hm1) ⟨43882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum066 (mem219 Elkies28.K28Q066.datum066 hm2) ⟨43883, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140984

namespace Row140985
local instance : Fact (Nat.Prime 532331) := ⟨Elkies28.K28Q066.datum067.prime⟩
noncomputable def split : SplitData 532331 where
  t0 := Elkies28.K28Q066.datum067.translatedRoot
  t1 := Elkies28.K28Q066.datum068.translatedRoot
  t2 := Elkies28.K28Q066.datum069.translatedRoot
  exponent := Elkies28.K28Q066.datum067.exponent
  root0 := Elkies28.K28Q066.datum067.root
  root1 := Elkies28.K28Q066.datum068.root
  root2 := Elkies28.K28Q066.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140985)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43884, by decide⟩ ⟨43885, by decide⟩ ⟨43886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140985) = [(43884, 2), (43885, 2), (43886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum067 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum068 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum069 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum067 (mem219 Elkies28.K28Q066.datum067 hm0) ⟨43884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum068 (mem219 Elkies28.K28Q066.datum068 hm1) ⟨43885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum069 (mem219 Elkies28.K28Q066.datum069 hm2) ⟨43886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140985

namespace Row140986
local instance : Fact (Nat.Prime 532531) := ⟨Elkies28.K28Q066.datum079.prime⟩
noncomputable def split : SplitData 532531 where
  t0 := Elkies28.K28Q066.datum079.translatedRoot
  t1 := Elkies28.K28Q066.datum080.translatedRoot
  t2 := Elkies28.K28Q066.datum081.translatedRoot
  exponent := Elkies28.K28Q066.datum079.exponent
  root0 := Elkies28.K28Q066.datum079.root
  root1 := Elkies28.K28Q066.datum080.root
  root2 := Elkies28.K28Q066.datum081.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140986)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43896, by decide⟩ ⟨43897, by decide⟩ ⟨43898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140986) = [(43896, 2), (43897, 2), (43898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum079 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum080 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum081 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum079 (mem219 Elkies28.K28Q066.datum079 hm0) ⟨43896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum080 (mem219 Elkies28.K28Q066.datum080 hm1) ⟨43897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum081 (mem219 Elkies28.K28Q066.datum081 hm2) ⟨43898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140986

namespace Row140987
local instance : Fact (Nat.Prime 532633) := ⟨Elkies28.K28Q066.datum085.prime⟩
noncomputable def split : SplitData 532633 where
  t0 := Elkies28.K28Q066.datum085.translatedRoot
  t1 := Elkies28.K28Q066.datum086.translatedRoot
  t2 := Elkies28.K28Q066.datum087.translatedRoot
  exponent := Elkies28.K28Q066.datum085.exponent
  root0 := Elkies28.K28Q066.datum085.root
  root1 := Elkies28.K28Q066.datum086.root
  root2 := Elkies28.K28Q066.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140987)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43902, by decide⟩ ⟨43903, by decide⟩ ⟨43904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140987) = [(43902, 2), (43903, 2), (43904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum085 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum086 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum087 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum085 (mem219 Elkies28.K28Q066.datum085 hm0) ⟨43902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum086 (mem219 Elkies28.K28Q066.datum086 hm1) ⟨43903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum087 (mem219 Elkies28.K28Q066.datum087 hm2) ⟨43904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140987

namespace Row140988
local instance : Fact (Nat.Prime 532757) := ⟨Elkies28.K28Q066.datum095.prime⟩
noncomputable def split : SplitData 532757 where
  t0 := Elkies28.K28Q066.datum095.translatedRoot
  t1 := Elkies28.K28Q066.datum096.translatedRoot
  t2 := Elkies28.K28Q066.datum097.translatedRoot
  exponent := Elkies28.K28Q066.datum095.exponent
  root0 := Elkies28.K28Q066.datum095.root
  root1 := Elkies28.K28Q066.datum096.root
  root2 := Elkies28.K28Q066.datum097.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140988)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43912, by decide⟩ ⟨43913, by decide⟩ ⟨43914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140988) = [(43912, 2), (43913, 2), (43914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum095 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum096 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum097 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum095 (mem219 Elkies28.K28Q066.datum095 hm0) ⟨43912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum096 (mem219 Elkies28.K28Q066.datum096 hm1) ⟨43913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum097 (mem219 Elkies28.K28Q066.datum097 hm2) ⟨43914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140988

namespace Row140989
local instance : Fact (Nat.Prime 532783) := ⟨Elkies28.K28Q066.datum099.prime⟩
noncomputable def split : SplitData 532783 where
  t0 := Elkies28.K28Q066.datum099.translatedRoot
  t1 := Elkies28.K28Q066.datum100.translatedRoot
  t2 := Elkies28.K28Q066.datum101.translatedRoot
  exponent := Elkies28.K28Q066.datum099.exponent
  root0 := Elkies28.K28Q066.datum099.root
  root1 := Elkies28.K28Q066.datum100.root
  root2 := Elkies28.K28Q066.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140989)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43916, by decide⟩ ⟨43917, by decide⟩ ⟨43918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140989) = [(43916, 2), (43917, 2), (43918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum099 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum100 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum101 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum099 (mem219 Elkies28.K28Q066.datum099 hm0) ⟨43916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum100 (mem219 Elkies28.K28Q066.datum100 hm1) ⟨43917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum101 (mem219 Elkies28.K28Q066.datum101 hm2) ⟨43918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140989

namespace Row140990
local instance : Fact (Nat.Prime 532867) := ⟨Elkies28.K28Q066.datum107.prime⟩
noncomputable def split : SplitData 532867 where
  t0 := Elkies28.K28Q066.datum107.translatedRoot
  t1 := Elkies28.K28Q066.datum108.translatedRoot
  t2 := Elkies28.K28Q066.datum109.translatedRoot
  exponent := Elkies28.K28Q066.datum107.exponent
  root0 := Elkies28.K28Q066.datum107.root
  root1 := Elkies28.K28Q066.datum108.root
  root2 := Elkies28.K28Q066.datum109.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140990)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43924, by decide⟩ ⟨43925, by decide⟩ ⟨43926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140990) = [(43924, 2), (43925, 2), (43926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum107 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum108 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum109 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum107 (mem219 Elkies28.K28Q066.datum107 hm0) ⟨43924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum108 (mem219 Elkies28.K28Q066.datum108 hm1) ⟨43925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum109 (mem219 Elkies28.K28Q066.datum109 hm2) ⟨43926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140990

namespace Row140991
local instance : Fact (Nat.Prime 532981) := ⟨Elkies28.K28Q066.datum113.prime⟩
noncomputable def split : SplitData 532981 where
  t0 := Elkies28.K28Q066.datum113.translatedRoot
  t1 := Elkies28.K28Q066.datum114.translatedRoot
  t2 := Elkies28.K28Q066.datum115.translatedRoot
  exponent := Elkies28.K28Q066.datum113.exponent
  root0 := Elkies28.K28Q066.datum113.root
  root1 := Elkies28.K28Q066.datum114.root
  root2 := Elkies28.K28Q066.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140991)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43930, by decide⟩ ⟨43931, by decide⟩ ⟨43932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140991) = [(43930, 2), (43931, 2), (43932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum113 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum114 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum115 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum113 (mem219 Elkies28.K28Q066.datum113 hm0) ⟨43930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum114 (mem219 Elkies28.K28Q066.datum114 hm1) ⟨43931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum115 (mem219 Elkies28.K28Q066.datum115 hm2) ⟨43932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140991

namespace Row140992
local instance : Fact (Nat.Prime 533003) := ⟨Elkies28.K28Q066.datum117.prime⟩
noncomputable def split : SplitData 533003 where
  t0 := Elkies28.K28Q066.datum117.translatedRoot
  t1 := Elkies28.K28Q066.datum118.translatedRoot
  t2 := Elkies28.K28Q066.datum119.translatedRoot
  exponent := Elkies28.K28Q066.datum117.exponent
  root0 := Elkies28.K28Q066.datum117.root
  root1 := Elkies28.K28Q066.datum118.root
  root2 := Elkies28.K28Q066.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140992)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43934, by decide⟩ ⟨43935, by decide⟩ ⟨43936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140992) = [(43934, 2), (43935, 2), (43936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum117 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum118 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum119 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum117 (mem219 Elkies28.K28Q066.datum117 hm0) ⟨43934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum118 (mem219 Elkies28.K28Q066.datum118 hm1) ⟨43935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum119 (mem219 Elkies28.K28Q066.datum119 hm2) ⟨43936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140992

namespace Row140993
local instance : Fact (Nat.Prime 533053) := ⟨Elkies28.K28Q066.datum124.prime⟩
noncomputable def split : SplitData 533053 where
  t0 := Elkies28.K28Q066.datum124.translatedRoot
  t1 := Elkies28.K28Q066.datum125.translatedRoot
  t2 := Elkies28.K28Q066.datum126.translatedRoot
  exponent := Elkies28.K28Q066.datum124.exponent
  root0 := Elkies28.K28Q066.datum124.root
  root1 := Elkies28.K28Q066.datum125.root
  root2 := Elkies28.K28Q066.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140993)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43941, by decide⟩ ⟨43942, by decide⟩ ⟨43943, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140993) = [(43941, 2), (43942, 2), (43943, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum124 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum125 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum126 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum124 (mem219 Elkies28.K28Q066.datum124 hm0) ⟨43941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum125 (mem219 Elkies28.K28Q066.datum125 hm1) ⟨43942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum126 (mem219 Elkies28.K28Q066.datum126 hm2) ⟨43943, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140993

namespace Row140994
local instance : Fact (Nat.Prime 533063) := ⟨Elkies28.K28Q066.datum127.prime⟩
noncomputable def split : SplitData 533063 where
  t0 := Elkies28.K28Q066.datum127.translatedRoot
  t1 := Elkies28.K28Q066.datum128.translatedRoot
  t2 := Elkies28.K28Q066.datum129.translatedRoot
  exponent := Elkies28.K28Q066.datum127.exponent
  root0 := Elkies28.K28Q066.datum127.root
  root1 := Elkies28.K28Q066.datum128.root
  root2 := Elkies28.K28Q066.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140994)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43944, by decide⟩ ⟨43945, by decide⟩ ⟨43946, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140994) = [(43944, 2), (43945, 2), (43946, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum127 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum128 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum129 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum127 (mem219 Elkies28.K28Q066.datum127 hm0) ⟨43944, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum128 (mem219 Elkies28.K28Q066.datum128 hm1) ⟨43945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum129 (mem219 Elkies28.K28Q066.datum129 hm2) ⟨43946, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140994

namespace Row140995
local instance : Fact (Nat.Prime 533077) := ⟨Elkies28.K28Q066.datum130.prime⟩
noncomputable def split : SplitData 533077 where
  t0 := Elkies28.K28Q066.datum130.translatedRoot
  t1 := Elkies28.K28Q066.datum131.translatedRoot
  t2 := Elkies28.K28Q066.datum132.translatedRoot
  exponent := Elkies28.K28Q066.datum130.exponent
  root0 := Elkies28.K28Q066.datum130.root
  root1 := Elkies28.K28Q066.datum131.root
  root2 := Elkies28.K28Q066.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140995)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43947, by decide⟩ ⟨43948, by decide⟩ ⟨43949, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140995) = [(43947, 2), (43948, 2), (43949, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum130 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum131 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum132 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum130 (mem219 Elkies28.K28Q066.datum130 hm0) ⟨43947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum131 (mem219 Elkies28.K28Q066.datum131 hm1) ⟨43948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum132 (mem219 Elkies28.K28Q066.datum132 hm2) ⟨43949, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140995

namespace Row140996
local instance : Fact (Nat.Prime 533111) := ⟨Elkies28.K28Q066.datum134.prime⟩
noncomputable def split : SplitData 533111 where
  t0 := Elkies28.K28Q066.datum134.translatedRoot
  t1 := Elkies28.K28Q066.datum135.translatedRoot
  t2 := Elkies28.K28Q066.datum136.translatedRoot
  exponent := Elkies28.K28Q066.datum134.exponent
  root0 := Elkies28.K28Q066.datum134.root
  root1 := Elkies28.K28Q066.datum135.root
  root2 := Elkies28.K28Q066.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140996)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43951, by decide⟩ ⟨43952, by decide⟩ ⟨43953, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140996) = [(43951, 2), (43952, 2), (43953, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum134 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum135 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum136 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum134 (mem219 Elkies28.K28Q066.datum134 hm0) ⟨43951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum135 (mem219 Elkies28.K28Q066.datum135 hm1) ⟨43952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum136 (mem219 Elkies28.K28Q066.datum136 hm2) ⟨43953, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140996

namespace Row140997
local instance : Fact (Nat.Prime 533177) := ⟨Elkies28.K28Q066.datum139.prime⟩
noncomputable def split : SplitData 533177 where
  t0 := Elkies28.K28Q066.datum139.translatedRoot
  t1 := Elkies28.K28Q066.datum140.translatedRoot
  t2 := Elkies28.K28Q066.datum141.translatedRoot
  exponent := Elkies28.K28Q066.datum139.exponent
  root0 := Elkies28.K28Q066.datum139.root
  root1 := Elkies28.K28Q066.datum140.root
  root2 := Elkies28.K28Q066.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140997)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43956, by decide⟩ ⟨43957, by decide⟩ ⟨43958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140997) = [(43956, 2), (43957, 2), (43958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum139 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum140 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum141 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum139 (mem219 Elkies28.K28Q066.datum139 hm0) ⟨43956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum140 (mem219 Elkies28.K28Q066.datum140 hm1) ⟨43957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum141 (mem219 Elkies28.K28Q066.datum141 hm2) ⟨43958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140997

namespace Row140998
local instance : Fact (Nat.Prime 533213) := ⟨Elkies28.K28Q066.datum143.prime⟩
noncomputable def split : SplitData 533213 where
  t0 := Elkies28.K28Q066.datum143.translatedRoot
  t1 := Elkies28.K28Q066.datum144.translatedRoot
  t2 := Elkies28.K28Q066.datum145.translatedRoot
  exponent := Elkies28.K28Q066.datum143.exponent
  root0 := Elkies28.K28Q066.datum143.root
  root1 := Elkies28.K28Q066.datum144.root
  root2 := Elkies28.K28Q066.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140998)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43960, by decide⟩ ⟨43961, by decide⟩ ⟨43962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140998) = [(43960, 2), (43961, 2), (43962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum143 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum144 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum145 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum143 (mem219 Elkies28.K28Q066.datum143 hm0) ⟨43960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum144 (mem219 Elkies28.K28Q066.datum144 hm1) ⟨43961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum145 (mem219 Elkies28.K28Q066.datum145 hm2) ⟨43962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140998

namespace Row140999
local instance : Fact (Nat.Prime 533227) := ⟨Elkies28.K28Q066.datum146.prime⟩
noncomputable def split : SplitData 533227 where
  t0 := Elkies28.K28Q066.datum146.translatedRoot
  t1 := Elkies28.K28Q066.datum147.translatedRoot
  t2 := Elkies28.K28Q066.datum148.translatedRoot
  exponent := Elkies28.K28Q066.datum146.exponent
  root0 := Elkies28.K28Q066.datum146.root
  root1 := Elkies28.K28Q066.datum147.root
  root2 := Elkies28.K28Q066.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 140999)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43963, by decide⟩ ⟨43964, by decide⟩ ⟨43965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 140999) = [(43963, 2), (43964, 2), (43965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum146 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum147 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum148 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum146 (mem219 Elkies28.K28Q066.datum146 hm0) ⟨43963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum147 (mem219 Elkies28.K28Q066.datum147 hm1) ⟨43964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum148 (mem219 Elkies28.K28Q066.datum148 hm2) ⟨43965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row140999

namespace Row141000
local instance : Fact (Nat.Prime 533249) := ⟨Elkies28.K28Q066.datum150.prime⟩
noncomputable def split : SplitData 533249 where
  t0 := Elkies28.K28Q066.datum150.translatedRoot
  t1 := Elkies28.K28Q066.datum151.translatedRoot
  t2 := Elkies28.K28Q066.datum152.translatedRoot
  exponent := Elkies28.K28Q066.datum150.exponent
  root0 := Elkies28.K28Q066.datum150.root
  root1 := Elkies28.K28Q066.datum151.root
  root2 := Elkies28.K28Q066.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141000)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43967, by decide⟩ ⟨43968, by decide⟩ ⟨43969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141000) = [(43967, 2), (43968, 2), (43969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum150 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum151 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum152 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum150 (mem219 Elkies28.K28Q066.datum150 hm0) ⟨43967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum151 (mem219 Elkies28.K28Q066.datum151 hm1) ⟨43968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum152 (mem219 Elkies28.K28Q066.datum152 hm2) ⟨43969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141000

namespace Row141001
local instance : Fact (Nat.Prime 533263) := ⟨Elkies28.K28Q066.datum154.prime⟩
noncomputable def split : SplitData 533263 where
  t0 := Elkies28.K28Q066.datum154.translatedRoot
  t1 := Elkies28.K28Q066.datum155.translatedRoot
  t2 := Elkies28.K28Q066.datum156.translatedRoot
  exponent := Elkies28.K28Q066.datum154.exponent
  root0 := Elkies28.K28Q066.datum154.root
  root1 := Elkies28.K28Q066.datum155.root
  root2 := Elkies28.K28Q066.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141001)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43971, by decide⟩ ⟨43972, by decide⟩ ⟨43973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141001) = [(43971, 2), (43972, 2), (43973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum154 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum155 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum156 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum154 (mem219 Elkies28.K28Q066.datum154 hm0) ⟨43971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum155 (mem219 Elkies28.K28Q066.datum155 hm1) ⟨43972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum156 (mem219 Elkies28.K28Q066.datum156 hm2) ⟨43973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141001

namespace Row141002
local instance : Fact (Nat.Prime 533389) := ⟨Elkies28.K28Q066.datum161.prime⟩
noncomputable def split : SplitData 533389 where
  t0 := Elkies28.K28Q066.datum161.translatedRoot
  t1 := Elkies28.K28Q066.datum162.translatedRoot
  t2 := Elkies28.K28Q066.datum163.translatedRoot
  exponent := Elkies28.K28Q066.datum161.exponent
  root0 := Elkies28.K28Q066.datum161.root
  root1 := Elkies28.K28Q066.datum162.root
  root2 := Elkies28.K28Q066.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141002)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43978, by decide⟩ ⟨43979, by decide⟩ ⟨43980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141002) = [(43978, 2), (43979, 2), (43980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum161 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum162 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum163 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum161 (mem219 Elkies28.K28Q066.datum161 hm0) ⟨43978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum162 (mem219 Elkies28.K28Q066.datum162 hm1) ⟨43979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum163 (mem219 Elkies28.K28Q066.datum163 hm2) ⟨43980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141002

namespace Row141003
local instance : Fact (Nat.Prime 533453) := ⟨Elkies28.K28Q066.datum167.prime⟩
noncomputable def split : SplitData 533453 where
  t0 := Elkies28.K28Q066.datum167.translatedRoot
  t1 := Elkies28.K28Q066.datum168.translatedRoot
  t2 := Elkies28.K28Q066.datum169.translatedRoot
  exponent := Elkies28.K28Q066.datum167.exponent
  root0 := Elkies28.K28Q066.datum167.root
  root1 := Elkies28.K28Q066.datum168.root
  root2 := Elkies28.K28Q066.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141003)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43984, by decide⟩ ⟨43985, by decide⟩ ⟨43986, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141003) = [(43984, 2), (43985, 2), (43986, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum167 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum168 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum169 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum167 (mem219 Elkies28.K28Q066.datum167 hm0) ⟨43984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum168 (mem219 Elkies28.K28Q066.datum168 hm1) ⟨43985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum169 (mem219 Elkies28.K28Q066.datum169 hm2) ⟨43986, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141003

namespace Row141004
local instance : Fact (Nat.Prime 533543) := ⟨Elkies28.K28Q066.datum170.prime⟩
noncomputable def split : SplitData 533543 where
  t0 := Elkies28.K28Q066.datum170.translatedRoot
  t1 := Elkies28.K28Q066.datum171.translatedRoot
  t2 := Elkies28.K28Q066.datum172.translatedRoot
  exponent := Elkies28.K28Q066.datum170.exponent
  root0 := Elkies28.K28Q066.datum170.root
  root1 := Elkies28.K28Q066.datum171.root
  root2 := Elkies28.K28Q066.datum172.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141004)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43987, by decide⟩ ⟨43988, by decide⟩ ⟨43989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141004) = [(43987, 2), (43988, 2), (43989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum170 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum171 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum172 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum170 (mem219 Elkies28.K28Q066.datum170 hm0) ⟨43987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum171 (mem219 Elkies28.K28Q066.datum171 hm1) ⟨43988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum172 (mem219 Elkies28.K28Q066.datum172 hm2) ⟨43989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141004

namespace Row141005
local instance : Fact (Nat.Prime 533573) := ⟨Elkies28.K28Q066.datum174.prime⟩
noncomputable def split : SplitData 533573 where
  t0 := Elkies28.K28Q066.datum174.translatedRoot
  t1 := Elkies28.K28Q066.datum175.translatedRoot
  t2 := Elkies28.K28Q066.datum176.translatedRoot
  exponent := Elkies28.K28Q066.datum174.exponent
  root0 := Elkies28.K28Q066.datum174.root
  root1 := Elkies28.K28Q066.datum175.root
  root2 := Elkies28.K28Q066.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141005)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43991, by decide⟩ ⟨43992, by decide⟩ ⟨43993, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141005) = [(43991, 2), (43992, 2), (43993, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum174 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum175 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum176 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum174 (mem219 Elkies28.K28Q066.datum174 hm0) ⟨43991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum175 (mem219 Elkies28.K28Q066.datum175 hm1) ⟨43992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum176 (mem219 Elkies28.K28Q066.datum176 hm2) ⟨43993, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141005

namespace Row141006
local instance : Fact (Nat.Prime 533593) := ⟨Elkies28.K28Q066.datum178.prime⟩
noncomputable def split : SplitData 533593 where
  t0 := Elkies28.K28Q066.datum178.translatedRoot
  t1 := Elkies28.K28Q066.datum179.translatedRoot
  t2 := Elkies28.K28Q066.datum180.translatedRoot
  exponent := Elkies28.K28Q066.datum178.exponent
  root0 := Elkies28.K28Q066.datum178.root
  root1 := Elkies28.K28Q066.datum179.root
  root2 := Elkies28.K28Q066.datum180.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141006)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨43995, by decide⟩ ⟨43996, by decide⟩ ⟨43997, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141006) = [(43995, 2), (43996, 2), (43997, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum178 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum179 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum180 ∈ Elkies28.K28C219.rawData := by simp [Elkies28.K28C219.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum178 (mem219 Elkies28.K28Q066.datum178 hm0) ⟨43995, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum179 (mem219 Elkies28.K28Q066.datum179 hm1) ⟨43996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum180 (mem219 Elkies28.K28Q066.datum180 hm2) ⟨43997, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141006

namespace Row141007
local instance : Fact (Nat.Prime 533671) := ⟨Elkies28.K28Q066.datum183.prime⟩
noncomputable def split : SplitData 533671 where
  t0 := Elkies28.K28Q066.datum183.translatedRoot
  t1 := Elkies28.K28Q066.datum184.translatedRoot
  t2 := Elkies28.K28Q066.datum185.translatedRoot
  exponent := Elkies28.K28Q066.datum183.exponent
  root0 := Elkies28.K28Q066.datum183.root
  root1 := Elkies28.K28Q066.datum184.root
  root2 := Elkies28.K28Q066.datum185.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141007)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44000, by decide⟩ ⟨44001, by decide⟩ ⟨44002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141007) = [(44000, 2), (44001, 2), (44002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum183 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum184 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum185 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum183 (mem220 Elkies28.K28Q066.datum183 hm0) ⟨44000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum184 (mem220 Elkies28.K28Q066.datum184 hm1) ⟨44001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum185 (mem220 Elkies28.K28Q066.datum185 hm2) ⟨44002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141007

namespace Row141008
local instance : Fact (Nat.Prime 533921) := ⟨Elkies28.K28Q066.datum199.prime⟩
noncomputable def split : SplitData 533921 where
  t0 := Elkies28.K28Q066.datum199.translatedRoot
  t1 := Elkies28.K28Q066.datum200.translatedRoot
  t2 := Elkies28.K28Q066.datum201.translatedRoot
  exponent := Elkies28.K28Q066.datum199.exponent
  root0 := Elkies28.K28Q066.datum199.root
  root1 := Elkies28.K28Q066.datum200.root
  root2 := Elkies28.K28Q066.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141008)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44016, by decide⟩ ⟨44017, by decide⟩ ⟨44018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141008) = [(44016, 2), (44017, 2), (44018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum199 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum200 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum201 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum199 (mem220 Elkies28.K28Q066.datum199 hm0) ⟨44016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum200 (mem220 Elkies28.K28Q066.datum200 hm1) ⟨44017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum201 (mem220 Elkies28.K28Q066.datum201 hm2) ⟨44018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141008

namespace Row141009
local instance : Fact (Nat.Prime 533963) := ⟨Elkies28.K28Q066.datum203.prime⟩
noncomputable def split : SplitData 533963 where
  t0 := Elkies28.K28Q066.datum203.translatedRoot
  t1 := Elkies28.K28Q066.datum204.translatedRoot
  t2 := Elkies28.K28Q066.datum205.translatedRoot
  exponent := Elkies28.K28Q066.datum203.exponent
  root0 := Elkies28.K28Q066.datum203.root
  root1 := Elkies28.K28Q066.datum204.root
  root2 := Elkies28.K28Q066.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141009)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44020, by decide⟩ ⟨44021, by decide⟩ ⟨44022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141009) = [(44020, 2), (44021, 2), (44022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum203 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum204 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum205 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum203 (mem220 Elkies28.K28Q066.datum203 hm0) ⟨44020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum204 (mem220 Elkies28.K28Q066.datum204 hm1) ⟨44021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum205 (mem220 Elkies28.K28Q066.datum205 hm2) ⟨44022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141009

namespace Row141010
local instance : Fact (Nat.Prime 533993) := ⟨Elkies28.K28Q066.datum207.prime⟩
noncomputable def split : SplitData 533993 where
  t0 := Elkies28.K28Q066.datum207.translatedRoot
  t1 := Elkies28.K28Q066.datum208.translatedRoot
  t2 := Elkies28.K28Q066.datum209.translatedRoot
  exponent := Elkies28.K28Q066.datum207.exponent
  root0 := Elkies28.K28Q066.datum207.root
  root1 := Elkies28.K28Q066.datum208.root
  root2 := Elkies28.K28Q066.datum209.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141010)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44024, by decide⟩ ⟨44025, by decide⟩ ⟨44026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141010) = [(44024, 2), (44025, 2), (44026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum207 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum208 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum209 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum207 (mem220 Elkies28.K28Q066.datum207 hm0) ⟨44024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum208 (mem220 Elkies28.K28Q066.datum208 hm1) ⟨44025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum209 (mem220 Elkies28.K28Q066.datum209 hm2) ⟨44026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141010

namespace Row141011
local instance : Fact (Nat.Prime 534073) := ⟨Elkies28.K28Q066.datum217.prime⟩
noncomputable def split : SplitData 534073 where
  t0 := Elkies28.K28Q066.datum217.translatedRoot
  t1 := Elkies28.K28Q066.datum218.translatedRoot
  t2 := Elkies28.K28Q066.datum219.translatedRoot
  exponent := Elkies28.K28Q066.datum217.exponent
  root0 := Elkies28.K28Q066.datum217.root
  root1 := Elkies28.K28Q066.datum218.root
  root2 := Elkies28.K28Q066.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141011)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44034, by decide⟩ ⟨44035, by decide⟩ ⟨44036, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141011) = [(44034, 2), (44035, 2), (44036, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum217 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum218 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum219 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum217 (mem220 Elkies28.K28Q066.datum217 hm0) ⟨44034, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum218 (mem220 Elkies28.K28Q066.datum218 hm1) ⟨44035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum219 (mem220 Elkies28.K28Q066.datum219 hm2) ⟨44036, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141011

namespace Row141012
local instance : Fact (Nat.Prime 534283) := ⟨Elkies28.K28Q066.datum227.prime⟩
noncomputable def split : SplitData 534283 where
  t0 := Elkies28.K28Q066.datum227.translatedRoot
  t1 := Elkies28.K28Q066.datum228.translatedRoot
  t2 := Elkies28.K28Q066.datum229.translatedRoot
  exponent := Elkies28.K28Q066.datum227.exponent
  root0 := Elkies28.K28Q066.datum227.root
  root1 := Elkies28.K28Q066.datum228.root
  root2 := Elkies28.K28Q066.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141012)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44044, by decide⟩ ⟨44045, by decide⟩ ⟨44046, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141012) = [(44044, 2), (44045, 2), (44046, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum227 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum228 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum229 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum227 (mem220 Elkies28.K28Q066.datum227 hm0) ⟨44044, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum228 (mem220 Elkies28.K28Q066.datum228 hm1) ⟨44045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum229 (mem220 Elkies28.K28Q066.datum229 hm2) ⟨44046, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141012

namespace Row141013
local instance : Fact (Nat.Prime 534407) := ⟨Elkies28.K28Q066.datum236.prime⟩
noncomputable def split : SplitData 534407 where
  t0 := Elkies28.K28Q066.datum236.translatedRoot
  t1 := Elkies28.K28Q066.datum237.translatedRoot
  t2 := Elkies28.K28Q066.datum238.translatedRoot
  exponent := Elkies28.K28Q066.datum236.exponent
  root0 := Elkies28.K28Q066.datum236.root
  root1 := Elkies28.K28Q066.datum237.root
  root2 := Elkies28.K28Q066.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141013)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44053, by decide⟩ ⟨44054, by decide⟩ ⟨44055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141013) = [(44053, 2), (44054, 2), (44055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum236 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum237 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum238 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum236 (mem220 Elkies28.K28Q066.datum236 hm0) ⟨44053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum237 (mem220 Elkies28.K28Q066.datum237 hm1) ⟨44054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum238 (mem220 Elkies28.K28Q066.datum238 hm2) ⟨44055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141013

namespace Row141014
local instance : Fact (Nat.Prime 534431) := ⟨Elkies28.K28Q066.datum239.prime⟩
noncomputable def split : SplitData 534431 where
  t0 := Elkies28.K28Q066.datum239.translatedRoot
  t1 := Elkies28.K28Q066.datum240.translatedRoot
  t2 := Elkies28.K28Q066.datum241.translatedRoot
  exponent := Elkies28.K28Q066.datum239.exponent
  root0 := Elkies28.K28Q066.datum239.root
  root1 := Elkies28.K28Q066.datum240.root
  root2 := Elkies28.K28Q066.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141014)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44056, by decide⟩ ⟨44057, by decide⟩ ⟨44058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141014) = [(44056, 2), (44057, 2), (44058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum239 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum240 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum241 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum239 (mem220 Elkies28.K28Q066.datum239 hm0) ⟨44056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum240 (mem220 Elkies28.K28Q066.datum240 hm1) ⟨44057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum241 (mem220 Elkies28.K28Q066.datum241 hm2) ⟨44058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141014

namespace Row141015
local instance : Fact (Nat.Prime 534491) := ⟨Elkies28.K28Q066.datum242.prime⟩
noncomputable def split : SplitData 534491 where
  t0 := Elkies28.K28Q066.datum242.translatedRoot
  t1 := Elkies28.K28Q066.datum243.translatedRoot
  t2 := Elkies28.K28Q066.datum244.translatedRoot
  exponent := Elkies28.K28Q066.datum242.exponent
  root0 := Elkies28.K28Q066.datum242.root
  root1 := Elkies28.K28Q066.datum243.root
  root2 := Elkies28.K28Q066.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141015)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44059, by decide⟩ ⟨44060, by decide⟩ ⟨44061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141015) = [(44059, 2), (44060, 2), (44061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum242 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum243 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum244 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum242 (mem220 Elkies28.K28Q066.datum242 hm0) ⟨44059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum243 (mem220 Elkies28.K28Q066.datum243 hm1) ⟨44060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum244 (mem220 Elkies28.K28Q066.datum244 hm2) ⟨44061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141015

namespace Row141016
local instance : Fact (Nat.Prime 534529) := ⟨Elkies28.K28Q066.datum246.prime⟩
noncomputable def split : SplitData 534529 where
  t0 := Elkies28.K28Q066.datum246.translatedRoot
  t1 := Elkies28.K28Q066.datum247.translatedRoot
  t2 := Elkies28.K28Q066.datum248.translatedRoot
  exponent := Elkies28.K28Q066.datum246.exponent
  root0 := Elkies28.K28Q066.datum246.root
  root1 := Elkies28.K28Q066.datum247.root
  root2 := Elkies28.K28Q066.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141016)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44063, by decide⟩ ⟨44064, by decide⟩ ⟨44065, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141016) = [(44063, 2), (44064, 2), (44065, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum246 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum247 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum248 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum246 (mem220 Elkies28.K28Q066.datum246 hm0) ⟨44063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum247 (mem220 Elkies28.K28Q066.datum247 hm1) ⟨44064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum248 (mem220 Elkies28.K28Q066.datum248 hm2) ⟨44065, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141016

namespace Row141017
local instance : Fact (Nat.Prime 534601) := ⟨Elkies28.K28Q066.datum252.prime⟩
noncomputable def split : SplitData 534601 where
  t0 := Elkies28.K28Q066.datum252.translatedRoot
  t1 := Elkies28.K28Q066.datum253.translatedRoot
  t2 := Elkies28.K28Q066.datum254.translatedRoot
  exponent := Elkies28.K28Q066.datum252.exponent
  root0 := Elkies28.K28Q066.datum252.root
  root1 := Elkies28.K28Q066.datum253.root
  root2 := Elkies28.K28Q066.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141017)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44069, by decide⟩ ⟨44070, by decide⟩ ⟨44071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141017) = [(44069, 2), (44070, 2), (44071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum252 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum253 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum254 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum252 (mem220 Elkies28.K28Q066.datum252 hm0) ⟨44069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum253 (mem220 Elkies28.K28Q066.datum253 hm1) ⟨44070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum254 (mem220 Elkies28.K28Q066.datum254 hm2) ⟨44071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141017

namespace Row141018
local instance : Fact (Nat.Prime 534889) := ⟨Elkies28.K28Q066.datum267.prime⟩
noncomputable def split : SplitData 534889 where
  t0 := Elkies28.K28Q066.datum267.translatedRoot
  t1 := Elkies28.K28Q066.datum268.translatedRoot
  t2 := Elkies28.K28Q066.datum269.translatedRoot
  exponent := Elkies28.K28Q066.datum267.exponent
  root0 := Elkies28.K28Q066.datum267.root
  root1 := Elkies28.K28Q066.datum268.root
  root2 := Elkies28.K28Q066.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141018)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44084, by decide⟩ ⟨44085, by decide⟩ ⟨44086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141018) = [(44084, 2), (44085, 2), (44086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum267 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum268 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum269 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum267 (mem220 Elkies28.K28Q066.datum267 hm0) ⟨44084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum268 (mem220 Elkies28.K28Q066.datum268 hm1) ⟨44085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum269 (mem220 Elkies28.K28Q066.datum269 hm2) ⟨44086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141018

namespace Row141019
local instance : Fact (Nat.Prime 535061) := ⟨Elkies28.K28Q066.datum274.prime⟩
noncomputable def split : SplitData 535061 where
  t0 := Elkies28.K28Q066.datum274.translatedRoot
  t1 := Elkies28.K28Q066.datum275.translatedRoot
  t2 := Elkies28.K28Q066.datum276.translatedRoot
  exponent := Elkies28.K28Q066.datum274.exponent
  root0 := Elkies28.K28Q066.datum274.root
  root1 := Elkies28.K28Q066.datum275.root
  root2 := Elkies28.K28Q066.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141019)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44091, by decide⟩ ⟨44092, by decide⟩ ⟨44093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141019) = [(44091, 2), (44092, 2), (44093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum274 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum275 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum276 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum274 (mem220 Elkies28.K28Q066.datum274 hm0) ⟨44091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum275 (mem220 Elkies28.K28Q066.datum275 hm1) ⟨44092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum276 (mem220 Elkies28.K28Q066.datum276 hm2) ⟨44093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141019

namespace Row141020
local instance : Fact (Nat.Prime 535151) := ⟨Elkies28.K28Q066.datum279.prime⟩
noncomputable def split : SplitData 535151 where
  t0 := Elkies28.K28Q066.datum279.translatedRoot
  t1 := Elkies28.K28Q066.datum280.translatedRoot
  t2 := Elkies28.K28Q066.datum281.translatedRoot
  exponent := Elkies28.K28Q066.datum279.exponent
  root0 := Elkies28.K28Q066.datum279.root
  root1 := Elkies28.K28Q066.datum280.root
  root2 := Elkies28.K28Q066.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141020)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44096, by decide⟩ ⟨44097, by decide⟩ ⟨44098, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141020) = [(44096, 2), (44097, 2), (44098, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum279 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum280 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum281 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum279 (mem220 Elkies28.K28Q066.datum279 hm0) ⟨44096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum280 (mem220 Elkies28.K28Q066.datum280 hm1) ⟨44097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum281 (mem220 Elkies28.K28Q066.datum281 hm2) ⟨44098, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141020

namespace Row141021
local instance : Fact (Nat.Prime 535181) := ⟨Elkies28.K28Q066.datum284.prime⟩
noncomputable def split : SplitData 535181 where
  t0 := Elkies28.K28Q066.datum284.translatedRoot
  t1 := Elkies28.K28Q066.datum285.translatedRoot
  t2 := Elkies28.K28Q066.datum286.translatedRoot
  exponent := Elkies28.K28Q066.datum284.exponent
  root0 := Elkies28.K28Q066.datum284.root
  root1 := Elkies28.K28Q066.datum285.root
  root2 := Elkies28.K28Q066.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141021)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44101, by decide⟩ ⟨44102, by decide⟩ ⟨44103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141021) = [(44101, 2), (44102, 2), (44103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum284 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum285 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum286 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum284 (mem220 Elkies28.K28Q066.datum284 hm0) ⟨44101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum285 (mem220 Elkies28.K28Q066.datum285 hm1) ⟨44102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum286 (mem220 Elkies28.K28Q066.datum286 hm2) ⟨44103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141021

namespace Row141022
local instance : Fact (Nat.Prime 535361) := ⟨Elkies28.K28Q066.datum297.prime⟩
noncomputable def split : SplitData 535361 where
  t0 := Elkies28.K28Q066.datum297.translatedRoot
  t1 := Elkies28.K28Q066.datum298.translatedRoot
  t2 := Elkies28.K28Q066.datum299.translatedRoot
  exponent := Elkies28.K28Q066.datum297.exponent
  root0 := Elkies28.K28Q066.datum297.root
  root1 := Elkies28.K28Q066.datum298.root
  root2 := Elkies28.K28Q066.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141022)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44114, by decide⟩ ⟨44115, by decide⟩ ⟨44116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141022) = [(44114, 2), (44115, 2), (44116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum297 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum298 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum299 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum297 (mem220 Elkies28.K28Q066.datum297 hm0) ⟨44114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum298 (mem220 Elkies28.K28Q066.datum298 hm1) ⟨44115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum299 (mem220 Elkies28.K28Q066.datum299 hm2) ⟨44116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141022

namespace Row141023
local instance : Fact (Nat.Prime 535499) := ⟨Elkies28.K28Q066.datum305.prime⟩
noncomputable def split : SplitData 535499 where
  t0 := Elkies28.K28Q066.datum305.translatedRoot
  t1 := Elkies28.K28Q066.datum306.translatedRoot
  t2 := Elkies28.K28Q066.datum307.translatedRoot
  exponent := Elkies28.K28Q066.datum305.exponent
  root0 := Elkies28.K28Q066.datum305.root
  root1 := Elkies28.K28Q066.datum306.root
  root2 := Elkies28.K28Q066.datum307.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141023)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44122, by decide⟩ ⟨44123, by decide⟩ ⟨44124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141023) = [(44122, 2), (44123, 2), (44124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum305 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum306 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum307 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum305 (mem220 Elkies28.K28Q066.datum305 hm0) ⟨44122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum306 (mem220 Elkies28.K28Q066.datum306 hm1) ⟨44123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum307 (mem220 Elkies28.K28Q066.datum307 hm2) ⟨44124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141023

namespace Row141024
local instance : Fact (Nat.Prime 535589) := ⟨Elkies28.K28Q066.datum312.prime⟩
noncomputable def split : SplitData 535589 where
  t0 := Elkies28.K28Q066.datum312.translatedRoot
  t1 := Elkies28.K28Q066.datum313.translatedRoot
  t2 := Elkies28.K28Q066.datum314.translatedRoot
  exponent := Elkies28.K28Q066.datum312.exponent
  root0 := Elkies28.K28Q066.datum312.root
  root1 := Elkies28.K28Q066.datum313.root
  root2 := Elkies28.K28Q066.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141024)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44129, by decide⟩ ⟨44130, by decide⟩ ⟨44131, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141024) = [(44129, 2), (44130, 2), (44131, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum312 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum313 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum314 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum312 (mem220 Elkies28.K28Q066.datum312 hm0) ⟨44129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum313 (mem220 Elkies28.K28Q066.datum313 hm1) ⟨44130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum314 (mem220 Elkies28.K28Q066.datum314 hm2) ⟨44131, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141024

namespace Row141025
local instance : Fact (Nat.Prime 535607) := ⟨Elkies28.K28Q066.datum315.prime⟩
noncomputable def split : SplitData 535607 where
  t0 := Elkies28.K28Q066.datum315.translatedRoot
  t1 := Elkies28.K28Q066.datum316.translatedRoot
  t2 := Elkies28.K28Q066.datum317.translatedRoot
  exponent := Elkies28.K28Q066.datum315.exponent
  root0 := Elkies28.K28Q066.datum315.root
  root1 := Elkies28.K28Q066.datum316.root
  root2 := Elkies28.K28Q066.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141025)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44132, by decide⟩ ⟨44133, by decide⟩ ⟨44134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141025) = [(44132, 2), (44133, 2), (44134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum315 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum316 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum317 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum315 (mem220 Elkies28.K28Q066.datum315 hm0) ⟨44132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum316 (mem220 Elkies28.K28Q066.datum316 hm1) ⟨44133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum317 (mem220 Elkies28.K28Q066.datum317 hm2) ⟨44134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141025

namespace Row141026
local instance : Fact (Nat.Prime 535637) := ⟨Elkies28.K28Q066.datum319.prime⟩
noncomputable def split : SplitData 535637 where
  t0 := Elkies28.K28Q066.datum319.translatedRoot
  t1 := Elkies28.K28Q066.datum320.translatedRoot
  t2 := Elkies28.K28Q066.datum321.translatedRoot
  exponent := Elkies28.K28Q066.datum319.exponent
  root0 := Elkies28.K28Q066.datum319.root
  root1 := Elkies28.K28Q066.datum320.root
  root2 := Elkies28.K28Q066.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141026)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44136, by decide⟩ ⟨44137, by decide⟩ ⟨44138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141026) = [(44136, 2), (44137, 2), (44138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum319 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum320 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum321 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum319 (mem220 Elkies28.K28Q066.datum319 hm0) ⟨44136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum320 (mem220 Elkies28.K28Q066.datum320 hm1) ⟨44137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum321 (mem220 Elkies28.K28Q066.datum321 hm2) ⟨44138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141026

namespace Row141027
local instance : Fact (Nat.Prime 535697) := ⟨Elkies28.K28Q066.datum323.prime⟩
noncomputable def split : SplitData 535697 where
  t0 := Elkies28.K28Q066.datum323.translatedRoot
  t1 := Elkies28.K28Q066.datum324.translatedRoot
  t2 := Elkies28.K28Q066.datum325.translatedRoot
  exponent := Elkies28.K28Q066.datum323.exponent
  root0 := Elkies28.K28Q066.datum323.root
  root1 := Elkies28.K28Q066.datum324.root
  root2 := Elkies28.K28Q066.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141027)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44140, by decide⟩ ⟨44141, by decide⟩ ⟨44142, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141027) = [(44140, 2), (44141, 2), (44142, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum323 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum324 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum325 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum323 (mem220 Elkies28.K28Q066.datum323 hm0) ⟨44140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum324 (mem220 Elkies28.K28Q066.datum324 hm1) ⟨44141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum325 (mem220 Elkies28.K28Q066.datum325 hm2) ⟨44142, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141027

namespace Row141028
local instance : Fact (Nat.Prime 535771) := ⟨Elkies28.K28Q066.datum331.prime⟩
noncomputable def split : SplitData 535771 where
  t0 := Elkies28.K28Q066.datum331.translatedRoot
  t1 := Elkies28.K28Q066.datum332.translatedRoot
  t2 := Elkies28.K28Q066.datum333.translatedRoot
  exponent := Elkies28.K28Q066.datum331.exponent
  root0 := Elkies28.K28Q066.datum331.root
  root1 := Elkies28.K28Q066.datum332.root
  root2 := Elkies28.K28Q066.datum333.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141028)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44148, by decide⟩ ⟨44149, by decide⟩ ⟨44150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141028) = [(44148, 2), (44149, 2), (44150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum331 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum332 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum333 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum331 (mem220 Elkies28.K28Q066.datum331 hm0) ⟨44148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum332 (mem220 Elkies28.K28Q066.datum332 hm1) ⟨44149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum333 (mem220 Elkies28.K28Q066.datum333 hm2) ⟨44150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141028

namespace Row141029
local instance : Fact (Nat.Prime 535861) := ⟨Elkies28.K28Q066.datum338.prime⟩
noncomputable def split : SplitData 535861 where
  t0 := Elkies28.K28Q066.datum338.translatedRoot
  t1 := Elkies28.K28Q066.datum339.translatedRoot
  t2 := Elkies28.K28Q066.datum340.translatedRoot
  exponent := Elkies28.K28Q066.datum338.exponent
  root0 := Elkies28.K28Q066.datum338.root
  root1 := Elkies28.K28Q066.datum339.root
  root2 := Elkies28.K28Q066.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141029)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44155, by decide⟩ ⟨44156, by decide⟩ ⟨44157, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141029) = [(44155, 2), (44156, 2), (44157, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum338 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum339 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum340 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum338 (mem220 Elkies28.K28Q066.datum338 hm0) ⟨44155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum339 (mem220 Elkies28.K28Q066.datum339 hm1) ⟨44156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum340 (mem220 Elkies28.K28Q066.datum340 hm2) ⟨44157, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141029

namespace Row141030
local instance : Fact (Nat.Prime 536017) := ⟨Elkies28.K28Q066.datum345.prime⟩
noncomputable def split : SplitData 536017 where
  t0 := Elkies28.K28Q066.datum345.translatedRoot
  t1 := Elkies28.K28Q066.datum346.translatedRoot
  t2 := Elkies28.K28Q066.datum347.translatedRoot
  exponent := Elkies28.K28Q066.datum345.exponent
  root0 := Elkies28.K28Q066.datum345.root
  root1 := Elkies28.K28Q066.datum346.root
  root2 := Elkies28.K28Q066.datum347.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141030)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44162, by decide⟩ ⟨44163, by decide⟩ ⟨44164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141030) = [(44162, 2), (44163, 2), (44164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum345 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum346 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum347 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum345 (mem220 Elkies28.K28Q066.datum345 hm0) ⟨44162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum346 (mem220 Elkies28.K28Q066.datum346 hm1) ⟨44163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum347 (mem220 Elkies28.K28Q066.datum347 hm2) ⟨44164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141030

namespace Row141031
local instance : Fact (Nat.Prime 536023) := ⟨Elkies28.K28Q066.datum348.prime⟩
noncomputable def split : SplitData 536023 where
  t0 := Elkies28.K28Q066.datum348.translatedRoot
  t1 := Elkies28.K28Q066.datum349.translatedRoot
  t2 := Elkies28.K28Q066.datum350.translatedRoot
  exponent := Elkies28.K28Q066.datum348.exponent
  root0 := Elkies28.K28Q066.datum348.root
  root1 := Elkies28.K28Q066.datum349.root
  root2 := Elkies28.K28Q066.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141031)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44165, by decide⟩ ⟨44166, by decide⟩ ⟨44167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141031) = [(44165, 2), (44166, 2), (44167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum348 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum349 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum350 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum348 (mem220 Elkies28.K28Q066.datum348 hm0) ⟨44165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum349 (mem220 Elkies28.K28Q066.datum349 hm1) ⟨44166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum350 (mem220 Elkies28.K28Q066.datum350 hm2) ⟨44167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141031

namespace Row141032
local instance : Fact (Nat.Prime 536267) := ⟨Elkies28.K28Q066.datum361.prime⟩
noncomputable def split : SplitData 536267 where
  t0 := Elkies28.K28Q066.datum361.translatedRoot
  t1 := Elkies28.K28Q066.datum362.translatedRoot
  t2 := Elkies28.K28Q066.datum363.translatedRoot
  exponent := Elkies28.K28Q066.datum361.exponent
  root0 := Elkies28.K28Q066.datum361.root
  root1 := Elkies28.K28Q066.datum362.root
  root2 := Elkies28.K28Q066.datum363.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141032)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44178, by decide⟩ ⟨44179, by decide⟩ ⟨44180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141032) = [(44178, 2), (44179, 2), (44180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum361 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum362 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum363 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum361 (mem220 Elkies28.K28Q066.datum361 hm0) ⟨44178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum362 (mem220 Elkies28.K28Q066.datum362 hm1) ⟨44179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum363 (mem220 Elkies28.K28Q066.datum363 hm2) ⟨44180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141032

namespace Row141033
local instance : Fact (Nat.Prime 536273) := ⟨Elkies28.K28Q066.datum364.prime⟩
noncomputable def split : SplitData 536273 where
  t0 := Elkies28.K28Q066.datum364.translatedRoot
  t1 := Elkies28.K28Q066.datum365.translatedRoot
  t2 := Elkies28.K28Q066.datum366.translatedRoot
  exponent := Elkies28.K28Q066.datum364.exponent
  root0 := Elkies28.K28Q066.datum364.root
  root1 := Elkies28.K28Q066.datum365.root
  root2 := Elkies28.K28Q066.datum366.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141033)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44181, by decide⟩ ⟨44182, by decide⟩ ⟨44183, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141033) = [(44181, 2), (44182, 2), (44183, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum364 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum365 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum366 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum364 (mem220 Elkies28.K28Q066.datum364 hm0) ⟨44181, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum365 (mem220 Elkies28.K28Q066.datum365 hm1) ⟨44182, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum366 (mem220 Elkies28.K28Q066.datum366 hm2) ⟨44183, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141033

namespace Row141034
local instance : Fact (Nat.Prime 536293) := ⟨Elkies28.K28Q066.datum368.prime⟩
noncomputable def split : SplitData 536293 where
  t0 := Elkies28.K28Q066.datum368.translatedRoot
  t1 := Elkies28.K28Q066.datum369.translatedRoot
  t2 := Elkies28.K28Q066.datum370.translatedRoot
  exponent := Elkies28.K28Q066.datum368.exponent
  root0 := Elkies28.K28Q066.datum368.root
  root1 := Elkies28.K28Q066.datum369.root
  root2 := Elkies28.K28Q066.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141034)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44185, by decide⟩ ⟨44186, by decide⟩ ⟨44187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141034) = [(44185, 2), (44186, 2), (44187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum368 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum369 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum370 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum368 (mem220 Elkies28.K28Q066.datum368 hm0) ⟨44185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum369 (mem220 Elkies28.K28Q066.datum369 hm1) ⟨44186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum370 (mem220 Elkies28.K28Q066.datum370 hm2) ⟨44187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141034

namespace Row141035
local instance : Fact (Nat.Prime 536311) := ⟨Elkies28.K28Q066.datum371.prime⟩
noncomputable def split : SplitData 536311 where
  t0 := Elkies28.K28Q066.datum371.translatedRoot
  t1 := Elkies28.K28Q066.datum372.translatedRoot
  t2 := Elkies28.K28Q066.datum373.translatedRoot
  exponent := Elkies28.K28Q066.datum371.exponent
  root0 := Elkies28.K28Q066.datum371.root
  root1 := Elkies28.K28Q066.datum372.root
  root2 := Elkies28.K28Q066.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141035)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44188, by decide⟩ ⟨44189, by decide⟩ ⟨44190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141035) = [(44188, 2), (44189, 2), (44190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum371 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum372 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum373 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum371 (mem220 Elkies28.K28Q066.datum371 hm0) ⟨44188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum372 (mem220 Elkies28.K28Q066.datum372 hm1) ⟨44189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum373 (mem220 Elkies28.K28Q066.datum373 hm2) ⟨44190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141035

namespace Row141036
local instance : Fact (Nat.Prime 536453) := ⟨Elkies28.K28Q066.datum380.prime⟩
noncomputable def split : SplitData 536453 where
  t0 := Elkies28.K28Q066.datum380.translatedRoot
  t1 := Elkies28.K28Q066.datum381.translatedRoot
  t2 := Elkies28.K28Q066.datum382.translatedRoot
  exponent := Elkies28.K28Q066.datum380.exponent
  root0 := Elkies28.K28Q066.datum380.root
  root1 := Elkies28.K28Q066.datum381.root
  root2 := Elkies28.K28Q066.datum382.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141036)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44197, by decide⟩ ⟨44198, by decide⟩ ⟨44199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141036) = [(44197, 2), (44198, 2), (44199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum380 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum381 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum382 ∈ Elkies28.K28C220.rawData := by simp [Elkies28.K28C220.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum380 (mem220 Elkies28.K28Q066.datum380 hm0) ⟨44197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum381 (mem220 Elkies28.K28Q066.datum381 hm1) ⟨44198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum382 (mem220 Elkies28.K28Q066.datum382 hm2) ⟨44199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141036

namespace Row141037
local instance : Fact (Nat.Prime 536491) := ⟨Elkies28.K28Q066.datum386.prime⟩
noncomputable def split : SplitData 536491 where
  t0 := Elkies28.K28Q066.datum386.translatedRoot
  t1 := Elkies28.K28Q066.datum387.translatedRoot
  t2 := Elkies28.K28Q066.datum388.translatedRoot
  exponent := Elkies28.K28Q066.datum386.exponent
  root0 := Elkies28.K28Q066.datum386.root
  root1 := Elkies28.K28Q066.datum387.root
  root2 := Elkies28.K28Q066.datum388.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141037)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44203, by decide⟩ ⟨44204, by decide⟩ ⟨44205, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141037) = [(44203, 2), (44204, 2), (44205, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum386 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum387 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum388 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum386 (mem221 Elkies28.K28Q066.datum386 hm0) ⟨44203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum387 (mem221 Elkies28.K28Q066.datum387 hm1) ⟨44204, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum388 (mem221 Elkies28.K28Q066.datum388 hm2) ⟨44205, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141037

namespace Row141038
local instance : Fact (Nat.Prime 536509) := ⟨Elkies28.K28Q066.datum389.prime⟩
noncomputable def split : SplitData 536509 where
  t0 := Elkies28.K28Q066.datum389.translatedRoot
  t1 := Elkies28.K28Q066.datum390.translatedRoot
  t2 := Elkies28.K28Q066.datum391.translatedRoot
  exponent := Elkies28.K28Q066.datum389.exponent
  root0 := Elkies28.K28Q066.datum389.root
  root1 := Elkies28.K28Q066.datum390.root
  root2 := Elkies28.K28Q066.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141038)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44206, by decide⟩ ⟨44207, by decide⟩ ⟨44208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141038) = [(44206, 2), (44207, 2), (44208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum389 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum390 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum391 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum389 (mem221 Elkies28.K28Q066.datum389 hm0) ⟨44206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum390 (mem221 Elkies28.K28Q066.datum390 hm1) ⟨44207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum391 (mem221 Elkies28.K28Q066.datum391 hm2) ⟨44208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141038

namespace Row141039
local instance : Fact (Nat.Prime 536609) := ⟨Elkies28.K28Q066.datum396.prime⟩
noncomputable def split : SplitData 536609 where
  t0 := Elkies28.K28Q066.datum396.translatedRoot
  t1 := Elkies28.K28Q066.datum397.translatedRoot
  t2 := Elkies28.K28Q066.datum398.translatedRoot
  exponent := Elkies28.K28Q066.datum396.exponent
  root0 := Elkies28.K28Q066.datum396.root
  root1 := Elkies28.K28Q066.datum397.root
  root2 := Elkies28.K28Q066.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141039)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44213, by decide⟩ ⟨44214, by decide⟩ ⟨44215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141039) = [(44213, 2), (44214, 2), (44215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum396 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum397 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q066.datum398 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q066.datum396 (mem221 Elkies28.K28Q066.datum396 hm0) ⟨44213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum397 (mem221 Elkies28.K28Q066.datum397 hm1) ⟨44214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q066.datum398 (mem221 Elkies28.K28Q066.datum398 hm2) ⟨44215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141039

namespace Row141040
local instance : Fact (Nat.Prime 536671) := ⟨Elkies28.K28Q067.datum000.prime⟩
noncomputable def split : SplitData 536671 where
  t0 := Elkies28.K28Q067.datum000.translatedRoot
  t1 := Elkies28.K28Q067.datum001.translatedRoot
  t2 := Elkies28.K28Q067.datum002.translatedRoot
  exponent := Elkies28.K28Q067.datum000.exponent
  root0 := Elkies28.K28Q067.datum000.root
  root1 := Elkies28.K28Q067.datum001.root
  root2 := Elkies28.K28Q067.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141040)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44217, by decide⟩ ⟨44218, by decide⟩ ⟨44219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141040) = [(44217, 2), (44218, 2), (44219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum000 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum001 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum002 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum000 (mem221 Elkies28.K28Q067.datum000 hm0) ⟨44217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum001 (mem221 Elkies28.K28Q067.datum001 hm1) ⟨44218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum002 (mem221 Elkies28.K28Q067.datum002 hm2) ⟨44219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141040

namespace Row141041
local instance : Fact (Nat.Prime 536687) := ⟨Elkies28.K28Q067.datum004.prime⟩
noncomputable def split : SplitData 536687 where
  t0 := Elkies28.K28Q067.datum004.translatedRoot
  t1 := Elkies28.K28Q067.datum005.translatedRoot
  t2 := Elkies28.K28Q067.datum006.translatedRoot
  exponent := Elkies28.K28Q067.datum004.exponent
  root0 := Elkies28.K28Q067.datum004.root
  root1 := Elkies28.K28Q067.datum005.root
  root2 := Elkies28.K28Q067.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141041)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44221, by decide⟩ ⟨44222, by decide⟩ ⟨44223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141041) = [(44221, 2), (44222, 2), (44223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum004 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum005 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum006 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum004 (mem221 Elkies28.K28Q067.datum004 hm0) ⟨44221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum005 (mem221 Elkies28.K28Q067.datum005 hm1) ⟨44222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum006 (mem221 Elkies28.K28Q067.datum006 hm2) ⟨44223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141041

namespace Row141042
local instance : Fact (Nat.Prime 536749) := ⟨Elkies28.K28Q067.datum008.prime⟩
noncomputable def split : SplitData 536749 where
  t0 := Elkies28.K28Q067.datum008.translatedRoot
  t1 := Elkies28.K28Q067.datum009.translatedRoot
  t2 := Elkies28.K28Q067.datum010.translatedRoot
  exponent := Elkies28.K28Q067.datum008.exponent
  root0 := Elkies28.K28Q067.datum008.root
  root1 := Elkies28.K28Q067.datum009.root
  root2 := Elkies28.K28Q067.datum010.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141042)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44225, by decide⟩ ⟨44226, by decide⟩ ⟨44227, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141042) = [(44225, 2), (44226, 2), (44227, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum008 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum009 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum010 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum008 (mem221 Elkies28.K28Q067.datum008 hm0) ⟨44225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum009 (mem221 Elkies28.K28Q067.datum009 hm1) ⟨44226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum010 (mem221 Elkies28.K28Q067.datum010 hm2) ⟨44227, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141042

namespace Row141043
local instance : Fact (Nat.Prime 536771) := ⟨Elkies28.K28Q067.datum011.prime⟩
noncomputable def split : SplitData 536771 where
  t0 := Elkies28.K28Q067.datum011.translatedRoot
  t1 := Elkies28.K28Q067.datum012.translatedRoot
  t2 := Elkies28.K28Q067.datum013.translatedRoot
  exponent := Elkies28.K28Q067.datum011.exponent
  root0 := Elkies28.K28Q067.datum011.root
  root1 := Elkies28.K28Q067.datum012.root
  root2 := Elkies28.K28Q067.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141043)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44228, by decide⟩ ⟨44229, by decide⟩ ⟨44230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141043) = [(44228, 2), (44229, 2), (44230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum011 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum012 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum013 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum011 (mem221 Elkies28.K28Q067.datum011 hm0) ⟨44228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum012 (mem221 Elkies28.K28Q067.datum012 hm1) ⟨44229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum013 (mem221 Elkies28.K28Q067.datum013 hm2) ⟨44230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141043

namespace Row141044
local instance : Fact (Nat.Prime 536791) := ⟨Elkies28.K28Q067.datum016.prime⟩
noncomputable def split : SplitData 536791 where
  t0 := Elkies28.K28Q067.datum016.translatedRoot
  t1 := Elkies28.K28Q067.datum017.translatedRoot
  t2 := Elkies28.K28Q067.datum018.translatedRoot
  exponent := Elkies28.K28Q067.datum016.exponent
  root0 := Elkies28.K28Q067.datum016.root
  root1 := Elkies28.K28Q067.datum017.root
  root2 := Elkies28.K28Q067.datum018.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141044)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44233, by decide⟩ ⟨44234, by decide⟩ ⟨44235, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141044) = [(44233, 2), (44234, 2), (44235, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum016 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum017 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum018 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum016 (mem221 Elkies28.K28Q067.datum016 hm0) ⟨44233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum017 (mem221 Elkies28.K28Q067.datum017 hm1) ⟨44234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum018 (mem221 Elkies28.K28Q067.datum018 hm2) ⟨44235, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141044

namespace Row141045
local instance : Fact (Nat.Prime 536947) := ⟨Elkies28.K28Q067.datum029.prime⟩
noncomputable def split : SplitData 536947 where
  t0 := Elkies28.K28Q067.datum029.translatedRoot
  t1 := Elkies28.K28Q067.datum030.translatedRoot
  t2 := Elkies28.K28Q067.datum031.translatedRoot
  exponent := Elkies28.K28Q067.datum029.exponent
  root0 := Elkies28.K28Q067.datum029.root
  root1 := Elkies28.K28Q067.datum030.root
  root2 := Elkies28.K28Q067.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141045)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44246, by decide⟩ ⟨44247, by decide⟩ ⟨44248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141045) = [(44246, 2), (44247, 2), (44248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum029 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum030 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum031 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum029 (mem221 Elkies28.K28Q067.datum029 hm0) ⟨44246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum030 (mem221 Elkies28.K28Q067.datum030 hm1) ⟨44247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum031 (mem221 Elkies28.K28Q067.datum031 hm2) ⟨44248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141045

namespace Row141046
local instance : Fact (Nat.Prime 536989) := ⟨Elkies28.K28Q067.datum034.prime⟩
noncomputable def split : SplitData 536989 where
  t0 := Elkies28.K28Q067.datum034.translatedRoot
  t1 := Elkies28.K28Q067.datum035.translatedRoot
  t2 := Elkies28.K28Q067.datum036.translatedRoot
  exponent := Elkies28.K28Q067.datum034.exponent
  root0 := Elkies28.K28Q067.datum034.root
  root1 := Elkies28.K28Q067.datum035.root
  root2 := Elkies28.K28Q067.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141046)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44251, by decide⟩ ⟨44252, by decide⟩ ⟨44253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141046) = [(44251, 2), (44252, 2), (44253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum034 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum035 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum036 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum034 (mem221 Elkies28.K28Q067.datum034 hm0) ⟨44251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum035 (mem221 Elkies28.K28Q067.datum035 hm1) ⟨44252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum036 (mem221 Elkies28.K28Q067.datum036 hm2) ⟨44253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141046

namespace Row141047
local instance : Fact (Nat.Prime 537029) := ⟨Elkies28.K28Q067.datum040.prime⟩
noncomputable def split : SplitData 537029 where
  t0 := Elkies28.K28Q067.datum040.translatedRoot
  t1 := Elkies28.K28Q067.datum041.translatedRoot
  t2 := Elkies28.K28Q067.datum042.translatedRoot
  exponent := Elkies28.K28Q067.datum040.exponent
  root0 := Elkies28.K28Q067.datum040.root
  root1 := Elkies28.K28Q067.datum041.root
  root2 := Elkies28.K28Q067.datum042.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141047)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨44257, by decide⟩ ⟨44258, by decide⟩ ⟨44259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141047) = [(44257, 2), (44258, 2), (44259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum040 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum041 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q067.datum042 ∈ Elkies28.K28C221.rawData := by simp [Elkies28.K28C221.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q067.datum040 (mem221 Elkies28.K28Q067.datum040 hm0) ⟨44257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum041 (mem221 Elkies28.K28Q067.datum041 hm1) ⟨44258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q067.datum042 (mem221 Elkies28.K28Q067.datum042 hm2) ⟨44259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141047

def part000 : List (Fin 149155) := [rowFin 140948, rowFin 140949, rowFin 140950, rowFin 140951, rowFin 140952, rowFin 140953, rowFin 140954, rowFin 140955, rowFin 140956, rowFin 140957]

def part001 : List (Fin 149155) := [rowFin 140958, rowFin 140959, rowFin 140960, rowFin 140961, rowFin 140962, rowFin 140963, rowFin 140964, rowFin 140965, rowFin 140966, rowFin 140967]

def part002 : List (Fin 149155) := [rowFin 140968, rowFin 140969, rowFin 140970, rowFin 140971, rowFin 140972, rowFin 140973, rowFin 140974, rowFin 140975, rowFin 140976, rowFin 140977]

def part003 : List (Fin 149155) := [rowFin 140978, rowFin 140979, rowFin 140980, rowFin 140981, rowFin 140982, rowFin 140983, rowFin 140984, rowFin 140985, rowFin 140986, rowFin 140987]

def part004 : List (Fin 149155) := [rowFin 140988, rowFin 140989, rowFin 140990, rowFin 140991, rowFin 140992, rowFin 140993, rowFin 140994, rowFin 140995, rowFin 140996, rowFin 140997]

def part005 : List (Fin 149155) := [rowFin 140998, rowFin 140999, rowFin 141000, rowFin 141001, rowFin 141002, rowFin 141003, rowFin 141004, rowFin 141005, rowFin 141006, rowFin 141007]

def part006 : List (Fin 149155) := [rowFin 141008, rowFin 141009, rowFin 141010, rowFin 141011, rowFin 141012, rowFin 141013, rowFin 141014, rowFin 141015, rowFin 141016, rowFin 141017]

def part007 : List (Fin 149155) := [rowFin 141018, rowFin 141019, rowFin 141020, rowFin 141021, rowFin 141022, rowFin 141023, rowFin 141024, rowFin 141025, rowFin 141026, rowFin 141027]

def part008 : List (Fin 149155) := [rowFin 141028, rowFin 141029, rowFin 141030, rowFin 141031, rowFin 141032, rowFin 141033, rowFin 141034, rowFin 141035, rowFin 141036, rowFin 141037]

def part009 : List (Fin 149155) := [rowFin 141038, rowFin 141039, rowFin 141040, rowFin 141041, rowFin 141042, rowFin 141043, rowFin 141044, rowFin 141045, rowFin 141046, rowFin 141047]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140948.done (And.intro Row140949.done (And.intro Row140950.done (And.intro Row140951.done (And.intro Row140952.done (And.intro Row140953.done (And.intro Row140954.done (And.intro Row140955.done (And.intro Row140956.done (Row140957.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140958.done (And.intro Row140959.done (And.intro Row140960.done (And.intro Row140961.done (And.intro Row140962.done (And.intro Row140963.done (And.intro Row140964.done (And.intro Row140965.done (And.intro Row140966.done (Row140967.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140968.done (And.intro Row140969.done (And.intro Row140970.done (And.intro Row140971.done (And.intro Row140972.done (And.intro Row140973.done (And.intro Row140974.done (And.intro Row140975.done (And.intro Row140976.done (Row140977.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140978.done (And.intro Row140979.done (And.intro Row140980.done (And.intro Row140981.done (And.intro Row140982.done (And.intro Row140983.done (And.intro Row140984.done (And.intro Row140985.done (And.intro Row140986.done (Row140987.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140988.done (And.intro Row140989.done (And.intro Row140990.done (And.intro Row140991.done (And.intro Row140992.done (And.intro Row140993.done (And.intro Row140994.done (And.intro Row140995.done (And.intro Row140996.done (Row140997.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row140998.done (And.intro Row140999.done (And.intro Row141000.done (And.intro Row141001.done (And.intro Row141002.done (And.intro Row141003.done (And.intro Row141004.done (And.intro Row141005.done (And.intro Row141006.done (Row141007.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141008.done (And.intro Row141009.done (And.intro Row141010.done (And.intro Row141011.done (And.intro Row141012.done (And.intro Row141013.done (And.intro Row141014.done (And.intro Row141015.done (And.intro Row141016.done (Row141017.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141018.done (And.intro Row141019.done (And.intro Row141020.done (And.intro Row141021.done (And.intro Row141022.done (And.intro Row141023.done (And.intro Row141024.done (And.intro Row141025.done (And.intro Row141026.done (Row141027.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141028.done (And.intro Row141029.done (And.intro Row141030.done (And.intro Row141031.done (And.intro Row141032.done (And.intro Row141033.done (And.intro Row141034.done (And.intro Row141035.done (And.intro Row141036.done (Row141037.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141038.done (And.intro Row141039.done (And.intro Row141040.done (And.intro Row141041.done (And.intro Row141042.done (And.intro Row141043.done (And.intro Row141044.done (And.intro Row141045.done (And.intro Row141046.done (Row141047.done)))))))))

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
end Elkies28.ScalarShards.G074
