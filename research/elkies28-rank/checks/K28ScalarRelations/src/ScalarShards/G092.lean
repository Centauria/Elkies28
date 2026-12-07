import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z007

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G092
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem273 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C273.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem274 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C274.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem275 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C275.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem276 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C276.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N034.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

namespace Row142748
local instance : Fact (Nat.Prime 676981) := ⟨Elkies28.K28Z007.datum233.prime⟩
noncomputable def split : SplitData 676981 where
  t0 := Elkies28.K28Z007.datum233.translatedRoot
  t1 := Elkies28.K28Z007.datum234.translatedRoot
  t2 := Elkies28.K28Z007.datum235.translatedRoot
  exponent := Elkies28.K28Z007.datum233.exponent
  root0 := Elkies28.K28Z007.datum233.root
  root1 := Elkies28.K28Z007.datum234.root
  root2 := Elkies28.K28Z007.datum235.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54650, by decide⟩ ⟨54651, by decide⟩ ⟨54652, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142748) = [(54650, 2), (54651, 2), (54652, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum233 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum234 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum235 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum233 (mem273 Elkies28.K28Z007.datum233 hm0) ⟨54650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum234 (mem273 Elkies28.K28Z007.datum234 hm1) ⟨54651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum235 (mem273 Elkies28.K28Z007.datum235 hm2) ⟨54652, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142748

namespace Row142749
local instance : Fact (Nat.Prime 677011) := ⟨Elkies28.K28Z007.datum237.prime⟩
noncomputable def split : SplitData 677011 where
  t0 := Elkies28.K28Z007.datum237.translatedRoot
  t1 := Elkies28.K28Z007.datum238.translatedRoot
  t2 := Elkies28.K28Z007.datum239.translatedRoot
  exponent := Elkies28.K28Z007.datum237.exponent
  root0 := Elkies28.K28Z007.datum237.root
  root1 := Elkies28.K28Z007.datum238.root
  root2 := Elkies28.K28Z007.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54654, by decide⟩ ⟨54655, by decide⟩ ⟨54656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142749) = [(54654, 2), (54655, 2), (54656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum237 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum238 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum239 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum237 (mem273 Elkies28.K28Z007.datum237 hm0) ⟨54654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum238 (mem273 Elkies28.K28Z007.datum238 hm1) ⟨54655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum239 (mem273 Elkies28.K28Z007.datum239 hm2) ⟨54656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142749

namespace Row142750
local instance : Fact (Nat.Prime 677041) := ⟨Elkies28.K28Z007.datum241.prime⟩
noncomputable def split : SplitData 677041 where
  t0 := Elkies28.K28Z007.datum241.translatedRoot
  t1 := Elkies28.K28Z007.datum242.translatedRoot
  t2 := Elkies28.K28Z007.datum243.translatedRoot
  exponent := Elkies28.K28Z007.datum241.exponent
  root0 := Elkies28.K28Z007.datum241.root
  root1 := Elkies28.K28Z007.datum242.root
  root2 := Elkies28.K28Z007.datum243.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54658, by decide⟩ ⟨54659, by decide⟩ ⟨54660, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142750) = [(54658, 2), (54659, 2), (54660, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum241 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum242 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum243 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum241 (mem273 Elkies28.K28Z007.datum241 hm0) ⟨54658, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum242 (mem273 Elkies28.K28Z007.datum242 hm1) ⟨54659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum243 (mem273 Elkies28.K28Z007.datum243 hm2) ⟨54660, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142750

namespace Row142751
local instance : Fact (Nat.Prime 677077) := ⟨Elkies28.K28Z007.datum244.prime⟩
noncomputable def split : SplitData 677077 where
  t0 := Elkies28.K28Z007.datum244.translatedRoot
  t1 := Elkies28.K28Z007.datum245.translatedRoot
  t2 := Elkies28.K28Z007.datum246.translatedRoot
  exponent := Elkies28.K28Z007.datum244.exponent
  root0 := Elkies28.K28Z007.datum244.root
  root1 := Elkies28.K28Z007.datum245.root
  root2 := Elkies28.K28Z007.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54661, by decide⟩ ⟨54662, by decide⟩ ⟨54663, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142751) = [(54661, 2), (54662, 2), (54663, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum244 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum245 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum246 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum244 (mem273 Elkies28.K28Z007.datum244 hm0) ⟨54661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum245 (mem273 Elkies28.K28Z007.datum245 hm1) ⟨54662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum246 (mem273 Elkies28.K28Z007.datum246 hm2) ⟨54663, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142751

namespace Row142752
local instance : Fact (Nat.Prime 677081) := ⟨Elkies28.K28Z007.datum247.prime⟩
noncomputable def split : SplitData 677081 where
  t0 := Elkies28.K28Z007.datum247.translatedRoot
  t1 := Elkies28.K28Z007.datum248.translatedRoot
  t2 := Elkies28.K28Z007.datum249.translatedRoot
  exponent := Elkies28.K28Z007.datum247.exponent
  root0 := Elkies28.K28Z007.datum247.root
  root1 := Elkies28.K28Z007.datum248.root
  root2 := Elkies28.K28Z007.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54664, by decide⟩ ⟨54665, by decide⟩ ⟨54666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142752) = [(54664, 2), (54665, 2), (54666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum247 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum248 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum249 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum247 (mem273 Elkies28.K28Z007.datum247 hm0) ⟨54664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum248 (mem273 Elkies28.K28Z007.datum248 hm1) ⟨54665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum249 (mem273 Elkies28.K28Z007.datum249 hm2) ⟨54666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142752

namespace Row142753
local instance : Fact (Nat.Prime 677177) := ⟨Elkies28.K28Z007.datum256.prime⟩
noncomputable def split : SplitData 677177 where
  t0 := Elkies28.K28Z007.datum256.translatedRoot
  t1 := Elkies28.K28Z007.datum257.translatedRoot
  t2 := Elkies28.K28Z007.datum258.translatedRoot
  exponent := Elkies28.K28Z007.datum256.exponent
  root0 := Elkies28.K28Z007.datum256.root
  root1 := Elkies28.K28Z007.datum257.root
  root2 := Elkies28.K28Z007.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54673, by decide⟩ ⟨54674, by decide⟩ ⟨54675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142753) = [(54673, 2), (54674, 2), (54675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum256 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum257 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum258 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum256 (mem273 Elkies28.K28Z007.datum256 hm0) ⟨54673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum257 (mem273 Elkies28.K28Z007.datum257 hm1) ⟨54674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum258 (mem273 Elkies28.K28Z007.datum258 hm2) ⟨54675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142753

namespace Row142754
local instance : Fact (Nat.Prime 677231) := ⟨Elkies28.K28Z007.datum261.prime⟩
noncomputable def split : SplitData 677231 where
  t0 := Elkies28.K28Z007.datum261.translatedRoot
  t1 := Elkies28.K28Z007.datum262.translatedRoot
  t2 := Elkies28.K28Z007.datum263.translatedRoot
  exponent := Elkies28.K28Z007.datum261.exponent
  root0 := Elkies28.K28Z007.datum261.root
  root1 := Elkies28.K28Z007.datum262.root
  root2 := Elkies28.K28Z007.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54678, by decide⟩ ⟨54679, by decide⟩ ⟨54680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142754) = [(54678, 2), (54679, 2), (54680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum261 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum262 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum263 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum261 (mem273 Elkies28.K28Z007.datum261 hm0) ⟨54678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum262 (mem273 Elkies28.K28Z007.datum262 hm1) ⟨54679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum263 (mem273 Elkies28.K28Z007.datum263 hm2) ⟨54680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142754

namespace Row142755
local instance : Fact (Nat.Prime 677531) := ⟨Elkies28.K28Z007.datum275.prime⟩
noncomputable def split : SplitData 677531 where
  t0 := Elkies28.K28Z007.datum275.translatedRoot
  t1 := Elkies28.K28Z007.datum276.translatedRoot
  t2 := Elkies28.K28Z007.datum277.translatedRoot
  exponent := Elkies28.K28Z007.datum275.exponent
  root0 := Elkies28.K28Z007.datum275.root
  root1 := Elkies28.K28Z007.datum276.root
  root2 := Elkies28.K28Z007.datum277.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54692, by decide⟩ ⟨54693, by decide⟩ ⟨54694, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142755) = [(54692, 2), (54693, 2), (54694, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum275 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum276 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum277 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum275 (mem273 Elkies28.K28Z007.datum275 hm0) ⟨54692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum276 (mem273 Elkies28.K28Z007.datum276 hm1) ⟨54693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum277 (mem273 Elkies28.K28Z007.datum277 hm2) ⟨54694, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142755

namespace Row142756
local instance : Fact (Nat.Prime 677791) := ⟨Elkies28.K28Z007.datum289.prime⟩
noncomputable def split : SplitData 677791 where
  t0 := Elkies28.K28Z007.datum289.translatedRoot
  t1 := Elkies28.K28Z007.datum290.translatedRoot
  t2 := Elkies28.K28Z007.datum291.translatedRoot
  exponent := Elkies28.K28Z007.datum289.exponent
  root0 := Elkies28.K28Z007.datum289.root
  root1 := Elkies28.K28Z007.datum290.root
  root2 := Elkies28.K28Z007.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54706, by decide⟩ ⟨54707, by decide⟩ ⟨54708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142756) = [(54706, 2), (54707, 2), (54708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum289 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum290 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum291 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum289 (mem273 Elkies28.K28Z007.datum289 hm0) ⟨54706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum290 (mem273 Elkies28.K28Z007.datum290 hm1) ⟨54707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum291 (mem273 Elkies28.K28Z007.datum291 hm2) ⟨54708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142756

namespace Row142757
local instance : Fact (Nat.Prime 677813) := ⟨Elkies28.K28Z007.datum292.prime⟩
noncomputable def split : SplitData 677813 where
  t0 := Elkies28.K28Z007.datum292.translatedRoot
  t1 := Elkies28.K28Z007.datum293.translatedRoot
  t2 := Elkies28.K28Z007.datum294.translatedRoot
  exponent := Elkies28.K28Z007.datum292.exponent
  root0 := Elkies28.K28Z007.datum292.root
  root1 := Elkies28.K28Z007.datum293.root
  root2 := Elkies28.K28Z007.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54709, by decide⟩ ⟨54710, by decide⟩ ⟨54711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142757) = [(54709, 2), (54710, 2), (54711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum292 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum293 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum294 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum292 (mem273 Elkies28.K28Z007.datum292 hm0) ⟨54709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum293 (mem273 Elkies28.K28Z007.datum293 hm1) ⟨54710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum294 (mem273 Elkies28.K28Z007.datum294 hm2) ⟨54711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142757

namespace Row142758
local instance : Fact (Nat.Prime 677953) := ⟨Elkies28.K28Z007.datum299.prime⟩
noncomputable def split : SplitData 677953 where
  t0 := Elkies28.K28Z007.datum299.translatedRoot
  t1 := Elkies28.K28Z007.datum300.translatedRoot
  t2 := Elkies28.K28Z007.datum301.translatedRoot
  exponent := Elkies28.K28Z007.datum299.exponent
  root0 := Elkies28.K28Z007.datum299.root
  root1 := Elkies28.K28Z007.datum300.root
  root2 := Elkies28.K28Z007.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54716, by decide⟩ ⟨54717, by decide⟩ ⟨54718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142758) = [(54716, 2), (54717, 2), (54718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum299 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum300 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum301 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum299 (mem273 Elkies28.K28Z007.datum299 hm0) ⟨54716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum300 (mem273 Elkies28.K28Z007.datum300 hm1) ⟨54717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum301 (mem273 Elkies28.K28Z007.datum301 hm2) ⟨54718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142758

namespace Row142759
local instance : Fact (Nat.Prime 678229) := ⟨Elkies28.K28Z007.datum311.prime⟩
noncomputable def split : SplitData 678229 where
  t0 := Elkies28.K28Z007.datum311.translatedRoot
  t1 := Elkies28.K28Z007.datum312.translatedRoot
  t2 := Elkies28.K28Z007.datum313.translatedRoot
  exponent := Elkies28.K28Z007.datum311.exponent
  root0 := Elkies28.K28Z007.datum311.root
  root1 := Elkies28.K28Z007.datum312.root
  root2 := Elkies28.K28Z007.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54728, by decide⟩ ⟨54729, by decide⟩ ⟨54730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142759) = [(54728, 2), (54729, 2), (54730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum311 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum312 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum313 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum311 (mem273 Elkies28.K28Z007.datum311 hm0) ⟨54728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum312 (mem273 Elkies28.K28Z007.datum312 hm1) ⟨54729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum313 (mem273 Elkies28.K28Z007.datum313 hm2) ⟨54730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142759

namespace Row142760
local instance : Fact (Nat.Prime 678371) := ⟨Elkies28.K28Z007.datum317.prime⟩
noncomputable def split : SplitData 678371 where
  t0 := Elkies28.K28Z007.datum317.translatedRoot
  t1 := Elkies28.K28Z007.datum318.translatedRoot
  t2 := Elkies28.K28Z007.datum319.translatedRoot
  exponent := Elkies28.K28Z007.datum317.exponent
  root0 := Elkies28.K28Z007.datum317.root
  root1 := Elkies28.K28Z007.datum318.root
  root2 := Elkies28.K28Z007.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54734, by decide⟩ ⟨54735, by decide⟩ ⟨54736, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142760) = [(54734, 2), (54735, 2), (54736, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum317 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum318 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum319 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum317 (mem273 Elkies28.K28Z007.datum317 hm0) ⟨54734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum318 (mem273 Elkies28.K28Z007.datum318 hm1) ⟨54735, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum319 (mem273 Elkies28.K28Z007.datum319 hm2) ⟨54736, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142760

namespace Row142761
local instance : Fact (Nat.Prime 678553) := ⟨Elkies28.K28Z007.datum326.prime⟩
noncomputable def split : SplitData 678553 where
  t0 := Elkies28.K28Z007.datum326.translatedRoot
  t1 := Elkies28.K28Z007.datum327.translatedRoot
  t2 := Elkies28.K28Z007.datum328.translatedRoot
  exponent := Elkies28.K28Z007.datum326.exponent
  root0 := Elkies28.K28Z007.datum326.root
  root1 := Elkies28.K28Z007.datum327.root
  root2 := Elkies28.K28Z007.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54743, by decide⟩ ⟨54744, by decide⟩ ⟨54745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142761) = [(54743, 2), (54744, 2), (54745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum326 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum327 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum328 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum326 (mem273 Elkies28.K28Z007.datum326 hm0) ⟨54743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum327 (mem273 Elkies28.K28Z007.datum327 hm1) ⟨54744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum328 (mem273 Elkies28.K28Z007.datum328 hm2) ⟨54745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142761

namespace Row142762
local instance : Fact (Nat.Prime 678563) := ⟨Elkies28.K28Z007.datum329.prime⟩
noncomputable def split : SplitData 678563 where
  t0 := Elkies28.K28Z007.datum329.translatedRoot
  t1 := Elkies28.K28Z007.datum330.translatedRoot
  t2 := Elkies28.K28Z007.datum331.translatedRoot
  exponent := Elkies28.K28Z007.datum329.exponent
  root0 := Elkies28.K28Z007.datum329.root
  root1 := Elkies28.K28Z007.datum330.root
  root2 := Elkies28.K28Z007.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54746, by decide⟩ ⟨54747, by decide⟩ ⟨54748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142762) = [(54746, 2), (54747, 2), (54748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum329 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum330 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum331 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum329 (mem273 Elkies28.K28Z007.datum329 hm0) ⟨54746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum330 (mem273 Elkies28.K28Z007.datum330 hm1) ⟨54747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum331 (mem273 Elkies28.K28Z007.datum331 hm2) ⟨54748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142762

namespace Row142763
local instance : Fact (Nat.Prime 678593) := ⟨Elkies28.K28Z007.datum334.prime⟩
noncomputable def split : SplitData 678593 where
  t0 := Elkies28.K28Z007.datum334.translatedRoot
  t1 := Elkies28.K28Z007.datum335.translatedRoot
  t2 := Elkies28.K28Z007.datum336.translatedRoot
  exponent := Elkies28.K28Z007.datum334.exponent
  root0 := Elkies28.K28Z007.datum334.root
  root1 := Elkies28.K28Z007.datum335.root
  root2 := Elkies28.K28Z007.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54751, by decide⟩ ⟨54752, by decide⟩ ⟨54753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142763) = [(54751, 2), (54752, 2), (54753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum334 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum335 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum336 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum334 (mem273 Elkies28.K28Z007.datum334 hm0) ⟨54751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum335 (mem273 Elkies28.K28Z007.datum335 hm1) ⟨54752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum336 (mem273 Elkies28.K28Z007.datum336 hm2) ⟨54753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142763

namespace Row142764
local instance : Fact (Nat.Prime 678649) := ⟨Elkies28.K28Z007.datum339.prime⟩
noncomputable def split : SplitData 678649 where
  t0 := Elkies28.K28Z007.datum339.translatedRoot
  t1 := Elkies28.K28Z007.datum340.translatedRoot
  t2 := Elkies28.K28Z007.datum341.translatedRoot
  exponent := Elkies28.K28Z007.datum339.exponent
  root0 := Elkies28.K28Z007.datum339.root
  root1 := Elkies28.K28Z007.datum340.root
  root2 := Elkies28.K28Z007.datum341.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54756, by decide⟩ ⟨54757, by decide⟩ ⟨54758, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142764) = [(54756, 2), (54757, 2), (54758, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum339 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum340 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum341 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum339 (mem273 Elkies28.K28Z007.datum339 hm0) ⟨54756, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum340 (mem273 Elkies28.K28Z007.datum340 hm1) ⟨54757, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum341 (mem273 Elkies28.K28Z007.datum341 hm2) ⟨54758, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142764

namespace Row142765
local instance : Fact (Nat.Prime 678659) := ⟨Elkies28.K28Z007.datum343.prime⟩
noncomputable def split : SplitData 678659 where
  t0 := Elkies28.K28Z007.datum343.translatedRoot
  t1 := Elkies28.K28Z007.datum344.translatedRoot
  t2 := Elkies28.K28Z007.datum345.translatedRoot
  exponent := Elkies28.K28Z007.datum343.exponent
  root0 := Elkies28.K28Z007.datum343.root
  root1 := Elkies28.K28Z007.datum344.root
  root2 := Elkies28.K28Z007.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54760, by decide⟩ ⟨54761, by decide⟩ ⟨54762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142765) = [(54760, 2), (54761, 2), (54762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum343 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum344 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum345 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum343 (mem273 Elkies28.K28Z007.datum343 hm0) ⟨54760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum344 (mem273 Elkies28.K28Z007.datum344 hm1) ⟨54761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum345 (mem273 Elkies28.K28Z007.datum345 hm2) ⟨54762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142765

namespace Row142766
local instance : Fact (Nat.Prime 678719) := ⟨Elkies28.K28Z007.datum346.prime⟩
noncomputable def split : SplitData 678719 where
  t0 := Elkies28.K28Z007.datum346.translatedRoot
  t1 := Elkies28.K28Z007.datum347.translatedRoot
  t2 := Elkies28.K28Z007.datum348.translatedRoot
  exponent := Elkies28.K28Z007.datum346.exponent
  root0 := Elkies28.K28Z007.datum346.root
  root1 := Elkies28.K28Z007.datum347.root
  root2 := Elkies28.K28Z007.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54763, by decide⟩ ⟨54764, by decide⟩ ⟨54765, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142766) = [(54763, 2), (54764, 2), (54765, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum346 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum347 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum348 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum346 (mem273 Elkies28.K28Z007.datum346 hm0) ⟨54763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum347 (mem273 Elkies28.K28Z007.datum347 hm1) ⟨54764, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum348 (mem273 Elkies28.K28Z007.datum348 hm2) ⟨54765, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142766

namespace Row142767
local instance : Fact (Nat.Prime 678721) := ⟨Elkies28.K28Z007.datum349.prime⟩
noncomputable def split : SplitData 678721 where
  t0 := Elkies28.K28Z007.datum349.translatedRoot
  t1 := Elkies28.K28Z007.datum350.translatedRoot
  t2 := Elkies28.K28Z007.datum351.translatedRoot
  exponent := Elkies28.K28Z007.datum349.exponent
  root0 := Elkies28.K28Z007.datum349.root
  root1 := Elkies28.K28Z007.datum350.root
  root2 := Elkies28.K28Z007.datum351.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54766, by decide⟩ ⟨54767, by decide⟩ ⟨54768, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142767) = [(54766, 2), (54767, 2), (54768, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum349 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum350 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum351 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum349 (mem273 Elkies28.K28Z007.datum349 hm0) ⟨54766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum350 (mem273 Elkies28.K28Z007.datum350 hm1) ⟨54767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum351 (mem273 Elkies28.K28Z007.datum351 hm2) ⟨54768, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142767

namespace Row142768
local instance : Fact (Nat.Prime 678767) := ⟨Elkies28.K28Z007.datum355.prime⟩
noncomputable def split : SplitData 678767 where
  t0 := Elkies28.K28Z007.datum355.translatedRoot
  t1 := Elkies28.K28Z007.datum356.translatedRoot
  t2 := Elkies28.K28Z007.datum357.translatedRoot
  exponent := Elkies28.K28Z007.datum355.exponent
  root0 := Elkies28.K28Z007.datum355.root
  root1 := Elkies28.K28Z007.datum356.root
  root2 := Elkies28.K28Z007.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54772, by decide⟩ ⟨54773, by decide⟩ ⟨54774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142768) = [(54772, 2), (54773, 2), (54774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum355 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum356 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum357 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum355 (mem273 Elkies28.K28Z007.datum355 hm0) ⟨54772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum356 (mem273 Elkies28.K28Z007.datum356 hm1) ⟨54773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum357 (mem273 Elkies28.K28Z007.datum357 hm2) ⟨54774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142768

namespace Row142769
local instance : Fact (Nat.Prime 678809) := ⟨Elkies28.K28Z007.datum359.prime⟩
noncomputable def split : SplitData 678809 where
  t0 := Elkies28.K28Z007.datum359.translatedRoot
  t1 := Elkies28.K28Z007.datum360.translatedRoot
  t2 := Elkies28.K28Z007.datum361.translatedRoot
  exponent := Elkies28.K28Z007.datum359.exponent
  root0 := Elkies28.K28Z007.datum359.root
  root1 := Elkies28.K28Z007.datum360.root
  root2 := Elkies28.K28Z007.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54776, by decide⟩ ⟨54777, by decide⟩ ⟨54778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142769) = [(54776, 2), (54777, 2), (54778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum359 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum360 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum361 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum359 (mem273 Elkies28.K28Z007.datum359 hm0) ⟨54776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum360 (mem273 Elkies28.K28Z007.datum360 hm1) ⟨54777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum361 (mem273 Elkies28.K28Z007.datum361 hm2) ⟨54778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142769

namespace Row142770
local instance : Fact (Nat.Prime 678823) := ⟨Elkies28.K28Z007.datum362.prime⟩
noncomputable def split : SplitData 678823 where
  t0 := Elkies28.K28Z007.datum362.translatedRoot
  t1 := Elkies28.K28Z007.datum363.translatedRoot
  t2 := Elkies28.K28Z007.datum364.translatedRoot
  exponent := Elkies28.K28Z007.datum362.exponent
  root0 := Elkies28.K28Z007.datum362.root
  root1 := Elkies28.K28Z007.datum363.root
  root2 := Elkies28.K28Z007.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54779, by decide⟩ ⟨54780, by decide⟩ ⟨54781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142770) = [(54779, 2), (54780, 2), (54781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum362 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum363 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum364 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum362 (mem273 Elkies28.K28Z007.datum362 hm0) ⟨54779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum363 (mem273 Elkies28.K28Z007.datum363 hm1) ⟨54780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum364 (mem273 Elkies28.K28Z007.datum364 hm2) ⟨54781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142770

namespace Row142771
local instance : Fact (Nat.Prime 678901) := ⟨Elkies28.K28Z007.datum368.prime⟩
noncomputable def split : SplitData 678901 where
  t0 := Elkies28.K28Z007.datum368.translatedRoot
  t1 := Elkies28.K28Z007.datum369.translatedRoot
  t2 := Elkies28.K28Z007.datum370.translatedRoot
  exponent := Elkies28.K28Z007.datum368.exponent
  root0 := Elkies28.K28Z007.datum368.root
  root1 := Elkies28.K28Z007.datum369.root
  root2 := Elkies28.K28Z007.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54785, by decide⟩ ⟨54786, by decide⟩ ⟨54787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142771) = [(54785, 2), (54786, 2), (54787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum368 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum369 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum370 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum368 (mem273 Elkies28.K28Z007.datum368 hm0) ⟨54785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum369 (mem273 Elkies28.K28Z007.datum369 hm1) ⟨54786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum370 (mem273 Elkies28.K28Z007.datum370 hm2) ⟨54787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142771

namespace Row142772
local instance : Fact (Nat.Prime 678907) := ⟨Elkies28.K28Z007.datum371.prime⟩
noncomputable def split : SplitData 678907 where
  t0 := Elkies28.K28Z007.datum371.translatedRoot
  t1 := Elkies28.K28Z007.datum372.translatedRoot
  t2 := Elkies28.K28Z007.datum373.translatedRoot
  exponent := Elkies28.K28Z007.datum371.exponent
  root0 := Elkies28.K28Z007.datum371.root
  root1 := Elkies28.K28Z007.datum372.root
  root2 := Elkies28.K28Z007.datum373.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54788, by decide⟩ ⟨54789, by decide⟩ ⟨54790, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142772) = [(54788, 2), (54789, 2), (54790, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum371 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum372 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum373 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum371 (mem273 Elkies28.K28Z007.datum371 hm0) ⟨54788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum372 (mem273 Elkies28.K28Z007.datum372 hm1) ⟨54789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum373 (mem273 Elkies28.K28Z007.datum373 hm2) ⟨54790, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142772

namespace Row142773
local instance : Fact (Nat.Prime 678949) := ⟨Elkies28.K28Z007.datum375.prime⟩
noncomputable def split : SplitData 678949 where
  t0 := Elkies28.K28Z007.datum375.translatedRoot
  t1 := Elkies28.K28Z007.datum376.translatedRoot
  t2 := Elkies28.K28Z007.datum377.translatedRoot
  exponent := Elkies28.K28Z007.datum375.exponent
  root0 := Elkies28.K28Z007.datum375.root
  root1 := Elkies28.K28Z007.datum376.root
  root2 := Elkies28.K28Z007.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54792, by decide⟩ ⟨54793, by decide⟩ ⟨54794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142773) = [(54792, 2), (54793, 2), (54794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum375 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum376 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum377 ∈ Elkies28.K28C273.rawData := by simp [Elkies28.K28C273.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum375 (mem273 Elkies28.K28Z007.datum375 hm0) ⟨54792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum376 (mem273 Elkies28.K28Z007.datum376 hm1) ⟨54793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum377 (mem273 Elkies28.K28Z007.datum377 hm2) ⟨54794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142773

namespace Row142774
local instance : Fact (Nat.Prime 679487) := ⟨Elkies28.K28Z007.datum402.prime⟩
noncomputable def split : SplitData 679487 where
  t0 := Elkies28.K28Z007.datum402.translatedRoot
  t1 := Elkies28.K28Z007.datum403.translatedRoot
  t2 := Elkies28.K28Z007.datum404.translatedRoot
  exponent := Elkies28.K28Z007.datum402.exponent
  root0 := Elkies28.K28Z007.datum402.root
  root1 := Elkies28.K28Z007.datum403.root
  root2 := Elkies28.K28Z007.datum404.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54819, by decide⟩ ⟨54820, by decide⟩ ⟨54821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142774) = [(54819, 2), (54820, 2), (54821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum402 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum403 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum404 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum402 (mem274 Elkies28.K28Z007.datum402 hm0) ⟨54819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum403 (mem274 Elkies28.K28Z007.datum403 hm1) ⟨54820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum404 (mem274 Elkies28.K28Z007.datum404 hm2) ⟨54821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142774

namespace Row142775
local instance : Fact (Nat.Prime 679501) := ⟨Elkies28.K28Z007.datum405.prime⟩
noncomputable def split : SplitData 679501 where
  t0 := Elkies28.K28Z007.datum405.translatedRoot
  t1 := Elkies28.K28Z007.datum406.translatedRoot
  t2 := Elkies28.K28Z007.datum407.translatedRoot
  exponent := Elkies28.K28Z007.datum405.exponent
  root0 := Elkies28.K28Z007.datum405.root
  root1 := Elkies28.K28Z007.datum406.root
  root2 := Elkies28.K28Z007.datum407.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54822, by decide⟩ ⟨54823, by decide⟩ ⟨54824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142775) = [(54822, 2), (54823, 2), (54824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum405 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum406 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum407 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum405 (mem274 Elkies28.K28Z007.datum405 hm0) ⟨54822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum406 (mem274 Elkies28.K28Z007.datum406 hm1) ⟨54823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum407 (mem274 Elkies28.K28Z007.datum407 hm2) ⟨54824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142775

namespace Row142776
local instance : Fact (Nat.Prime 679517) := ⟨Elkies28.K28Z007.datum408.prime⟩
noncomputable def split : SplitData 679517 where
  t0 := Elkies28.K28Z007.datum408.translatedRoot
  t1 := Elkies28.K28Z007.datum409.translatedRoot
  t2 := Elkies28.K28Z007.datum410.translatedRoot
  exponent := Elkies28.K28Z007.datum408.exponent
  root0 := Elkies28.K28Z007.datum408.root
  root1 := Elkies28.K28Z007.datum409.root
  root2 := Elkies28.K28Z007.datum410.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54825, by decide⟩ ⟨54826, by decide⟩ ⟨54827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142776) = [(54825, 2), (54826, 2), (54827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum408 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum409 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum410 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum408 (mem274 Elkies28.K28Z007.datum408 hm0) ⟨54825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum409 (mem274 Elkies28.K28Z007.datum409 hm1) ⟨54826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum410 (mem274 Elkies28.K28Z007.datum410 hm2) ⟨54827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142776

namespace Row142777
local instance : Fact (Nat.Prime 679531) := ⟨Elkies28.K28Z007.datum411.prime⟩
noncomputable def split : SplitData 679531 where
  t0 := Elkies28.K28Z007.datum411.translatedRoot
  t1 := Elkies28.K28Z007.datum412.translatedRoot
  t2 := Elkies28.K28Z007.datum413.translatedRoot
  exponent := Elkies28.K28Z007.datum411.exponent
  root0 := Elkies28.K28Z007.datum411.root
  root1 := Elkies28.K28Z007.datum412.root
  root2 := Elkies28.K28Z007.datum413.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54828, by decide⟩ ⟨54829, by decide⟩ ⟨54830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142777) = [(54828, 2), (54829, 2), (54830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum411 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum412 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum413 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum411 (mem274 Elkies28.K28Z007.datum411 hm0) ⟨54828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum412 (mem274 Elkies28.K28Z007.datum412 hm1) ⟨54829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum413 (mem274 Elkies28.K28Z007.datum413 hm2) ⟨54830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142777

namespace Row142778
local instance : Fact (Nat.Prime 679607) := ⟨Elkies28.K28Z007.datum416.prime⟩
noncomputable def split : SplitData 679607 where
  t0 := Elkies28.K28Z007.datum416.translatedRoot
  t1 := Elkies28.K28Z007.datum417.translatedRoot
  t2 := Elkies28.K28Z007.datum418.translatedRoot
  exponent := Elkies28.K28Z007.datum416.exponent
  root0 := Elkies28.K28Z007.datum416.root
  root1 := Elkies28.K28Z007.datum417.root
  root2 := Elkies28.K28Z007.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54833, by decide⟩ ⟨54834, by decide⟩ ⟨54835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142778) = [(54833, 2), (54834, 2), (54835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum416 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum417 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum418 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum416 (mem274 Elkies28.K28Z007.datum416 hm0) ⟨54833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum417 (mem274 Elkies28.K28Z007.datum417 hm1) ⟨54834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum418 (mem274 Elkies28.K28Z007.datum418 hm2) ⟨54835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142778

namespace Row142779
local instance : Fact (Nat.Prime 679837) := ⟨Elkies28.K28Z007.datum429.prime⟩
noncomputable def split : SplitData 679837 where
  t0 := Elkies28.K28Z007.datum429.translatedRoot
  t1 := Elkies28.K28Z007.datum430.translatedRoot
  t2 := Elkies28.K28Z007.datum431.translatedRoot
  exponent := Elkies28.K28Z007.datum429.exponent
  root0 := Elkies28.K28Z007.datum429.root
  root1 := Elkies28.K28Z007.datum430.root
  root2 := Elkies28.K28Z007.datum431.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54846, by decide⟩ ⟨54847, by decide⟩ ⟨54848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142779) = [(54846, 2), (54847, 2), (54848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum429 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum430 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum431 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum429 (mem274 Elkies28.K28Z007.datum429 hm0) ⟨54846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum430 (mem274 Elkies28.K28Z007.datum430 hm1) ⟨54847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum431 (mem274 Elkies28.K28Z007.datum431 hm2) ⟨54848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142779

namespace Row142780
local instance : Fact (Nat.Prime 679981) := ⟨Elkies28.K28Z007.datum442.prime⟩
noncomputable def split : SplitData 679981 where
  t0 := Elkies28.K28Z007.datum442.translatedRoot
  t1 := Elkies28.K28Z007.datum443.translatedRoot
  t2 := Elkies28.K28Z007.datum444.translatedRoot
  exponent := Elkies28.K28Z007.datum442.exponent
  root0 := Elkies28.K28Z007.datum442.root
  root1 := Elkies28.K28Z007.datum443.root
  root2 := Elkies28.K28Z007.datum444.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54859, by decide⟩ ⟨54860, by decide⟩ ⟨54861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142780) = [(54859, 2), (54860, 2), (54861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum442 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum443 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum444 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum442 (mem274 Elkies28.K28Z007.datum442 hm0) ⟨54859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum443 (mem274 Elkies28.K28Z007.datum443 hm1) ⟨54860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum444 (mem274 Elkies28.K28Z007.datum444 hm2) ⟨54861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142780

namespace Row142781
local instance : Fact (Nat.Prime 680059) := ⟨Elkies28.K28Z007.datum449.prime⟩
noncomputable def split : SplitData 680059 where
  t0 := Elkies28.K28Z007.datum449.translatedRoot
  t1 := Elkies28.K28Z007.datum450.translatedRoot
  t2 := Elkies28.K28Z007.datum451.translatedRoot
  exponent := Elkies28.K28Z007.datum449.exponent
  root0 := Elkies28.K28Z007.datum449.root
  root1 := Elkies28.K28Z007.datum450.root
  root2 := Elkies28.K28Z007.datum451.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54866, by decide⟩ ⟨54867, by decide⟩ ⟨54868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142781) = [(54866, 2), (54867, 2), (54868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum449 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum450 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum451 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum449 (mem274 Elkies28.K28Z007.datum449 hm0) ⟨54866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum450 (mem274 Elkies28.K28Z007.datum450 hm1) ⟨54867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum451 (mem274 Elkies28.K28Z007.datum451 hm2) ⟨54868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142781

namespace Row142782
local instance : Fact (Nat.Prime 680077) := ⟨Elkies28.K28Z007.datum452.prime⟩
noncomputable def split : SplitData 680077 where
  t0 := Elkies28.K28Z007.datum452.translatedRoot
  t1 := Elkies28.K28Z007.datum453.translatedRoot
  t2 := Elkies28.K28Z007.datum454.translatedRoot
  exponent := Elkies28.K28Z007.datum452.exponent
  root0 := Elkies28.K28Z007.datum452.root
  root1 := Elkies28.K28Z007.datum453.root
  root2 := Elkies28.K28Z007.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54869, by decide⟩ ⟨54870, by decide⟩ ⟨54871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142782) = [(54869, 2), (54870, 2), (54871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum452 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum453 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum454 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum452 (mem274 Elkies28.K28Z007.datum452 hm0) ⟨54869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum453 (mem274 Elkies28.K28Z007.datum453 hm1) ⟨54870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum454 (mem274 Elkies28.K28Z007.datum454 hm2) ⟨54871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142782

namespace Row142783
local instance : Fact (Nat.Prime 680123) := ⟨Elkies28.K28Z007.datum457.prime⟩
noncomputable def split : SplitData 680123 where
  t0 := Elkies28.K28Z007.datum457.translatedRoot
  t1 := Elkies28.K28Z007.datum458.translatedRoot
  t2 := Elkies28.K28Z007.datum459.translatedRoot
  exponent := Elkies28.K28Z007.datum457.exponent
  root0 := Elkies28.K28Z007.datum457.root
  root1 := Elkies28.K28Z007.datum458.root
  root2 := Elkies28.K28Z007.datum459.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54874, by decide⟩ ⟨54875, by decide⟩ ⟨54876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142783) = [(54874, 2), (54875, 2), (54876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum457 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum458 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum459 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum457 (mem274 Elkies28.K28Z007.datum457 hm0) ⟨54874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum458 (mem274 Elkies28.K28Z007.datum458 hm1) ⟨54875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum459 (mem274 Elkies28.K28Z007.datum459 hm2) ⟨54876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142783

namespace Row142784
local instance : Fact (Nat.Prime 680177) := ⟨Elkies28.K28Z007.datum463.prime⟩
noncomputable def split : SplitData 680177 where
  t0 := Elkies28.K28Z007.datum463.translatedRoot
  t1 := Elkies28.K28Z007.datum464.translatedRoot
  t2 := Elkies28.K28Z007.datum465.translatedRoot
  exponent := Elkies28.K28Z007.datum463.exponent
  root0 := Elkies28.K28Z007.datum463.root
  root1 := Elkies28.K28Z007.datum464.root
  root2 := Elkies28.K28Z007.datum465.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54880, by decide⟩ ⟨54881, by decide⟩ ⟨54882, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142784) = [(54880, 2), (54881, 2), (54882, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum463 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum464 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum465 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum463 (mem274 Elkies28.K28Z007.datum463 hm0) ⟨54880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum464 (mem274 Elkies28.K28Z007.datum464 hm1) ⟨54881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum465 (mem274 Elkies28.K28Z007.datum465 hm2) ⟨54882, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142784

namespace Row142785
local instance : Fact (Nat.Prime 680209) := ⟨Elkies28.K28Z007.datum467.prime⟩
noncomputable def split : SplitData 680209 where
  t0 := Elkies28.K28Z007.datum467.translatedRoot
  t1 := Elkies28.K28Z007.datum468.translatedRoot
  t2 := Elkies28.K28Z007.datum469.translatedRoot
  exponent := Elkies28.K28Z007.datum467.exponent
  root0 := Elkies28.K28Z007.datum467.root
  root1 := Elkies28.K28Z007.datum468.root
  root2 := Elkies28.K28Z007.datum469.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54884, by decide⟩ ⟨54885, by decide⟩ ⟨54886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142785) = [(54884, 2), (54885, 2), (54886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum467 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum468 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum469 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum467 (mem274 Elkies28.K28Z007.datum467 hm0) ⟨54884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum468 (mem274 Elkies28.K28Z007.datum468 hm1) ⟨54885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum469 (mem274 Elkies28.K28Z007.datum469 hm2) ⟨54886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142785

namespace Row142786
local instance : Fact (Nat.Prime 680213) := ⟨Elkies28.K28Z007.datum470.prime⟩
noncomputable def split : SplitData 680213 where
  t0 := Elkies28.K28Z007.datum470.translatedRoot
  t1 := Elkies28.K28Z007.datum471.translatedRoot
  t2 := Elkies28.K28Z007.datum472.translatedRoot
  exponent := Elkies28.K28Z007.datum470.exponent
  root0 := Elkies28.K28Z007.datum470.root
  root1 := Elkies28.K28Z007.datum471.root
  root2 := Elkies28.K28Z007.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54887, by decide⟩ ⟨54888, by decide⟩ ⟨54889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142786) = [(54887, 2), (54888, 2), (54889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum470 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum471 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum472 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum470 (mem274 Elkies28.K28Z007.datum470 hm0) ⟨54887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum471 (mem274 Elkies28.K28Z007.datum471 hm1) ⟨54888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum472 (mem274 Elkies28.K28Z007.datum472 hm2) ⟨54889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142786

namespace Row142787
local instance : Fact (Nat.Prime 680263) := ⟨Elkies28.K28Z007.datum475.prime⟩
noncomputable def split : SplitData 680263 where
  t0 := Elkies28.K28Z007.datum475.translatedRoot
  t1 := Elkies28.K28Z007.datum476.translatedRoot
  t2 := Elkies28.K28Z007.datum477.translatedRoot
  exponent := Elkies28.K28Z007.datum475.exponent
  root0 := Elkies28.K28Z007.datum475.root
  root1 := Elkies28.K28Z007.datum476.root
  root2 := Elkies28.K28Z007.datum477.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54892, by decide⟩ ⟨54893, by decide⟩ ⟨54894, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142787) = [(54892, 2), (54893, 2), (54894, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum475 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum476 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum477 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum475 (mem274 Elkies28.K28Z007.datum475 hm0) ⟨54892, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum476 (mem274 Elkies28.K28Z007.datum476 hm1) ⟨54893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum477 (mem274 Elkies28.K28Z007.datum477 hm2) ⟨54894, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142787

namespace Row142788
local instance : Fact (Nat.Prime 680341) := ⟨Elkies28.K28Z007.datum482.prime⟩
noncomputable def split : SplitData 680341 where
  t0 := Elkies28.K28Z007.datum482.translatedRoot
  t1 := Elkies28.K28Z007.datum483.translatedRoot
  t2 := Elkies28.K28Z007.datum484.translatedRoot
  exponent := Elkies28.K28Z007.datum482.exponent
  root0 := Elkies28.K28Z007.datum482.root
  root1 := Elkies28.K28Z007.datum483.root
  root2 := Elkies28.K28Z007.datum484.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54899, by decide⟩ ⟨54900, by decide⟩ ⟨54901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142788) = [(54899, 2), (54900, 2), (54901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum482 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum483 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum484 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum482 (mem274 Elkies28.K28Z007.datum482 hm0) ⟨54899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum483 (mem274 Elkies28.K28Z007.datum483 hm1) ⟨54900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum484 (mem274 Elkies28.K28Z007.datum484 hm2) ⟨54901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142788

namespace Row142789
local instance : Fact (Nat.Prime 680377) := ⟨Elkies28.K28Z007.datum485.prime⟩
noncomputable def split : SplitData 680377 where
  t0 := Elkies28.K28Z007.datum485.translatedRoot
  t1 := Elkies28.K28Z007.datum486.translatedRoot
  t2 := Elkies28.K28Z007.datum487.translatedRoot
  exponent := Elkies28.K28Z007.datum485.exponent
  root0 := Elkies28.K28Z007.datum485.root
  root1 := Elkies28.K28Z007.datum486.root
  root2 := Elkies28.K28Z007.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54902, by decide⟩ ⟨54903, by decide⟩ ⟨54904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142789) = [(54902, 2), (54903, 2), (54904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum485 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum486 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum487 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum485 (mem274 Elkies28.K28Z007.datum485 hm0) ⟨54902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum486 (mem274 Elkies28.K28Z007.datum486 hm1) ⟨54903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum487 (mem274 Elkies28.K28Z007.datum487 hm2) ⟨54904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142789

namespace Row142790
local instance : Fact (Nat.Prime 680507) := ⟨Elkies28.K28Z007.datum496.prime⟩
noncomputable def split : SplitData 680507 where
  t0 := Elkies28.K28Z007.datum496.translatedRoot
  t1 := Elkies28.K28Z007.datum497.translatedRoot
  t2 := Elkies28.K28Z007.datum498.translatedRoot
  exponent := Elkies28.K28Z007.datum496.exponent
  root0 := Elkies28.K28Z007.datum496.root
  root1 := Elkies28.K28Z007.datum497.root
  root2 := Elkies28.K28Z007.datum498.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54913, by decide⟩ ⟨54914, by decide⟩ ⟨54915, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142790) = [(54913, 2), (54914, 2), (54915, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum496 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum497 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum498 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum496 (mem274 Elkies28.K28Z007.datum496 hm0) ⟨54913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum497 (mem274 Elkies28.K28Z007.datum497 hm1) ⟨54914, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum498 (mem274 Elkies28.K28Z007.datum498 hm2) ⟨54915, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142790

namespace Row142791
local instance : Fact (Nat.Prime 680509) := ⟨Elkies28.K28Z007.datum499.prime⟩
noncomputable def split : SplitData 680509 where
  t0 := Elkies28.K28Z007.datum499.translatedRoot
  t1 := Elkies28.K28Z007.datum500.translatedRoot
  t2 := Elkies28.K28Z007.datum501.translatedRoot
  exponent := Elkies28.K28Z007.datum499.exponent
  root0 := Elkies28.K28Z007.datum499.root
  root1 := Elkies28.K28Z007.datum500.root
  root2 := Elkies28.K28Z007.datum501.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54916, by decide⟩ ⟨54917, by decide⟩ ⟨54918, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142791) = [(54916, 2), (54917, 2), (54918, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum499 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum500 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum501 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum499 (mem274 Elkies28.K28Z007.datum499 hm0) ⟨54916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum500 (mem274 Elkies28.K28Z007.datum500 hm1) ⟨54917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum501 (mem274 Elkies28.K28Z007.datum501 hm2) ⟨54918, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142791

namespace Row142792
local instance : Fact (Nat.Prime 680569) := ⟨Elkies28.K28Z007.datum503.prime⟩
noncomputable def split : SplitData 680569 where
  t0 := Elkies28.K28Z007.datum503.translatedRoot
  t1 := Elkies28.K28Z007.datum504.translatedRoot
  t2 := Elkies28.K28Z007.datum505.translatedRoot
  exponent := Elkies28.K28Z007.datum503.exponent
  root0 := Elkies28.K28Z007.datum503.root
  root1 := Elkies28.K28Z007.datum504.root
  root2 := Elkies28.K28Z007.datum505.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54920, by decide⟩ ⟨54921, by decide⟩ ⟨54922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142792) = [(54920, 2), (54921, 2), (54922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum503 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum504 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum505 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum503 (mem274 Elkies28.K28Z007.datum503 hm0) ⟨54920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum504 (mem274 Elkies28.K28Z007.datum504 hm1) ⟨54921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum505 (mem274 Elkies28.K28Z007.datum505 hm2) ⟨54922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142792

namespace Row142793
local instance : Fact (Nat.Prime 680681) := ⟨Elkies28.K28Z007.datum510.prime⟩
noncomputable def split : SplitData 680681 where
  t0 := Elkies28.K28Z007.datum510.translatedRoot
  t1 := Elkies28.K28Z007.datum511.translatedRoot
  t2 := Elkies28.K28Z007.datum512.translatedRoot
  exponent := Elkies28.K28Z007.datum510.exponent
  root0 := Elkies28.K28Z007.datum510.root
  root1 := Elkies28.K28Z007.datum511.root
  root2 := Elkies28.K28Z007.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54927, by decide⟩ ⟨54928, by decide⟩ ⟨54929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142793) = [(54927, 2), (54928, 2), (54929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum510 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum511 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum512 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum510 (mem274 Elkies28.K28Z007.datum510 hm0) ⟨54927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum511 (mem274 Elkies28.K28Z007.datum511 hm1) ⟨54928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum512 (mem274 Elkies28.K28Z007.datum512 hm2) ⟨54929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142793

namespace Row142794
local instance : Fact (Nat.Prime 680809) := ⟨Elkies28.K28Z007.datum517.prime⟩
noncomputable def split : SplitData 680809 where
  t0 := Elkies28.K28Z007.datum517.translatedRoot
  t1 := Elkies28.K28Z007.datum518.translatedRoot
  t2 := Elkies28.K28Z007.datum519.translatedRoot
  exponent := Elkies28.K28Z007.datum517.exponent
  root0 := Elkies28.K28Z007.datum517.root
  root1 := Elkies28.K28Z007.datum518.root
  root2 := Elkies28.K28Z007.datum519.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54934, by decide⟩ ⟨54935, by decide⟩ ⟨54936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142794) = [(54934, 2), (54935, 2), (54936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum517 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum518 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum519 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum517 (mem274 Elkies28.K28Z007.datum517 hm0) ⟨54934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum518 (mem274 Elkies28.K28Z007.datum518 hm1) ⟨54935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum519 (mem274 Elkies28.K28Z007.datum519 hm2) ⟨54936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142794

namespace Row142795
local instance : Fact (Nat.Prime 680879) := ⟨Elkies28.K28Z007.datum522.prime⟩
noncomputable def split : SplitData 680879 where
  t0 := Elkies28.K28Z007.datum522.translatedRoot
  t1 := Elkies28.K28Z007.datum523.translatedRoot
  t2 := Elkies28.K28Z007.datum524.translatedRoot
  exponent := Elkies28.K28Z007.datum522.exponent
  root0 := Elkies28.K28Z007.datum522.root
  root1 := Elkies28.K28Z007.datum523.root
  root2 := Elkies28.K28Z007.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54939, by decide⟩ ⟨54940, by decide⟩ ⟨54941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142795) = [(54939, 2), (54940, 2), (54941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum522 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum523 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum524 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum522 (mem274 Elkies28.K28Z007.datum522 hm0) ⟨54939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum523 (mem274 Elkies28.K28Z007.datum523 hm1) ⟨54940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum524 (mem274 Elkies28.K28Z007.datum524 hm2) ⟨54941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142795

namespace Row142796
local instance : Fact (Nat.Prime 681137) := ⟨Elkies28.K28Z007.datum536.prime⟩
noncomputable def split : SplitData 681137 where
  t0 := Elkies28.K28Z007.datum536.translatedRoot
  t1 := Elkies28.K28Z007.datum537.translatedRoot
  t2 := Elkies28.K28Z007.datum538.translatedRoot
  exponent := Elkies28.K28Z007.datum536.exponent
  root0 := Elkies28.K28Z007.datum536.root
  root1 := Elkies28.K28Z007.datum537.root
  root2 := Elkies28.K28Z007.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54953, by decide⟩ ⟨54954, by decide⟩ ⟨54955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142796) = [(54953, 2), (54954, 2), (54955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum536 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum537 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum538 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum536 (mem274 Elkies28.K28Z007.datum536 hm0) ⟨54953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum537 (mem274 Elkies28.K28Z007.datum537 hm1) ⟨54954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum538 (mem274 Elkies28.K28Z007.datum538 hm2) ⟨54955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142796

namespace Row142797
local instance : Fact (Nat.Prime 681221) := ⟨Elkies28.K28Z007.datum541.prime⟩
noncomputable def split : SplitData 681221 where
  t0 := Elkies28.K28Z007.datum541.translatedRoot
  t1 := Elkies28.K28Z007.datum542.translatedRoot
  t2 := Elkies28.K28Z007.datum543.translatedRoot
  exponent := Elkies28.K28Z007.datum541.exponent
  root0 := Elkies28.K28Z007.datum541.root
  root1 := Elkies28.K28Z007.datum542.root
  root2 := Elkies28.K28Z007.datum543.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54958, by decide⟩ ⟨54959, by decide⟩ ⟨54960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142797) = [(54958, 2), (54959, 2), (54960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum541 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum542 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum543 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum541 (mem274 Elkies28.K28Z007.datum541 hm0) ⟨54958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum542 (mem274 Elkies28.K28Z007.datum542 hm1) ⟨54959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum543 (mem274 Elkies28.K28Z007.datum543 hm2) ⟨54960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142797

namespace Row142798
local instance : Fact (Nat.Prime 681311) := ⟨Elkies28.K28Z007.datum546.prime⟩
noncomputable def split : SplitData 681311 where
  t0 := Elkies28.K28Z007.datum546.translatedRoot
  t1 := Elkies28.K28Z007.datum547.translatedRoot
  t2 := Elkies28.K28Z007.datum548.translatedRoot
  exponent := Elkies28.K28Z007.datum546.exponent
  root0 := Elkies28.K28Z007.datum546.root
  root1 := Elkies28.K28Z007.datum547.root
  root2 := Elkies28.K28Z007.datum548.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54963, by decide⟩ ⟨54964, by decide⟩ ⟨54965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142798) = [(54963, 2), (54964, 2), (54965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum546 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum547 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum548 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum546 (mem274 Elkies28.K28Z007.datum546 hm0) ⟨54963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum547 (mem274 Elkies28.K28Z007.datum547 hm1) ⟨54964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum548 (mem274 Elkies28.K28Z007.datum548 hm2) ⟨54965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142798

namespace Row142799
local instance : Fact (Nat.Prime 681487) := ⟨Elkies28.K28Z007.datum554.prime⟩
noncomputable def split : SplitData 681487 where
  t0 := Elkies28.K28Z007.datum554.translatedRoot
  t1 := Elkies28.K28Z007.datum555.translatedRoot
  t2 := Elkies28.K28Z007.datum556.translatedRoot
  exponent := Elkies28.K28Z007.datum554.exponent
  root0 := Elkies28.K28Z007.datum554.root
  root1 := Elkies28.K28Z007.datum555.root
  root2 := Elkies28.K28Z007.datum556.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54971, by decide⟩ ⟨54972, by decide⟩ ⟨54973, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142799) = [(54971, 2), (54972, 2), (54973, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum554 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum555 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum556 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum554 (mem274 Elkies28.K28Z007.datum554 hm0) ⟨54971, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum555 (mem274 Elkies28.K28Z007.datum555 hm1) ⟨54972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum556 (mem274 Elkies28.K28Z007.datum556 hm2) ⟨54973, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142799

namespace Row142800
local instance : Fact (Nat.Prime 681557) := ⟨Elkies28.K28Z007.datum560.prime⟩
noncomputable def split : SplitData 681557 where
  t0 := Elkies28.K28Z007.datum560.translatedRoot
  t1 := Elkies28.K28Z007.datum561.translatedRoot
  t2 := Elkies28.K28Z007.datum562.translatedRoot
  exponent := Elkies28.K28Z007.datum560.exponent
  root0 := Elkies28.K28Z007.datum560.root
  root1 := Elkies28.K28Z007.datum561.root
  root2 := Elkies28.K28Z007.datum562.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54977, by decide⟩ ⟨54978, by decide⟩ ⟨54979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142800) = [(54977, 2), (54978, 2), (54979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum560 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum561 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum562 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum560 (mem274 Elkies28.K28Z007.datum560 hm0) ⟨54977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum561 (mem274 Elkies28.K28Z007.datum561 hm1) ⟨54978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum562 (mem274 Elkies28.K28Z007.datum562 hm2) ⟨54979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142800

namespace Row142801
local instance : Fact (Nat.Prime 681589) := ⟨Elkies28.K28Z007.datum563.prime⟩
noncomputable def split : SplitData 681589 where
  t0 := Elkies28.K28Z007.datum563.translatedRoot
  t1 := Elkies28.K28Z007.datum564.translatedRoot
  t2 := Elkies28.K28Z007.datum565.translatedRoot
  exponent := Elkies28.K28Z007.datum563.exponent
  root0 := Elkies28.K28Z007.datum563.root
  root1 := Elkies28.K28Z007.datum564.root
  root2 := Elkies28.K28Z007.datum565.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54980, by decide⟩ ⟨54981, by decide⟩ ⟨54982, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142801) = [(54980, 2), (54981, 2), (54982, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum563 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum564 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum565 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum563 (mem274 Elkies28.K28Z007.datum563 hm0) ⟨54980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum564 (mem274 Elkies28.K28Z007.datum564 hm1) ⟨54981, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum565 (mem274 Elkies28.K28Z007.datum565 hm2) ⟨54982, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142801

namespace Row142802
local instance : Fact (Nat.Prime 681613) := ⟨Elkies28.K28Z007.datum566.prime⟩
noncomputable def split : SplitData 681613 where
  t0 := Elkies28.K28Z007.datum566.translatedRoot
  t1 := Elkies28.K28Z007.datum567.translatedRoot
  t2 := Elkies28.K28Z007.datum568.translatedRoot
  exponent := Elkies28.K28Z007.datum566.exponent
  root0 := Elkies28.K28Z007.datum566.root
  root1 := Elkies28.K28Z007.datum567.root
  root2 := Elkies28.K28Z007.datum568.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54983, by decide⟩ ⟨54984, by decide⟩ ⟨54985, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142802) = [(54983, 2), (54984, 2), (54985, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum566 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum567 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum568 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum566 (mem274 Elkies28.K28Z007.datum566 hm0) ⟨54983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum567 (mem274 Elkies28.K28Z007.datum567 hm1) ⟨54984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum568 (mem274 Elkies28.K28Z007.datum568 hm2) ⟨54985, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142802

namespace Row142803
local instance : Fact (Nat.Prime 681647) := ⟨Elkies28.K28Z007.datum570.prime⟩
noncomputable def split : SplitData 681647 where
  t0 := Elkies28.K28Z007.datum570.translatedRoot
  t1 := Elkies28.K28Z007.datum571.translatedRoot
  t2 := Elkies28.K28Z007.datum572.translatedRoot
  exponent := Elkies28.K28Z007.datum570.exponent
  root0 := Elkies28.K28Z007.datum570.root
  root1 := Elkies28.K28Z007.datum571.root
  root2 := Elkies28.K28Z007.datum572.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54987, by decide⟩ ⟨54988, by decide⟩ ⟨54989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142803) = [(54987, 2), (54988, 2), (54989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum570 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum571 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum572 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum570 (mem274 Elkies28.K28Z007.datum570 hm0) ⟨54987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum571 (mem274 Elkies28.K28Z007.datum571 hm1) ⟨54988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum572 (mem274 Elkies28.K28Z007.datum572 hm2) ⟨54989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142803

namespace Row142804
local instance : Fact (Nat.Prime 681673) := ⟨Elkies28.K28Z007.datum573.prime⟩
noncomputable def split : SplitData 681673 where
  t0 := Elkies28.K28Z007.datum573.translatedRoot
  t1 := Elkies28.K28Z007.datum574.translatedRoot
  t2 := Elkies28.K28Z007.datum575.translatedRoot
  exponent := Elkies28.K28Z007.datum573.exponent
  root0 := Elkies28.K28Z007.datum573.root
  root1 := Elkies28.K28Z007.datum574.root
  root2 := Elkies28.K28Z007.datum575.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54990, by decide⟩ ⟨54991, by decide⟩ ⟨54992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142804) = [(54990, 2), (54991, 2), (54992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum573 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum574 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum575 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum573 (mem274 Elkies28.K28Z007.datum573 hm0) ⟨54990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum574 (mem274 Elkies28.K28Z007.datum574 hm1) ⟨54991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum575 (mem274 Elkies28.K28Z007.datum575 hm2) ⟨54992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142804

namespace Row142805
local instance : Fact (Nat.Prime 681809) := ⟨Elkies28.K28Z007.datum580.prime⟩
noncomputable def split : SplitData 681809 where
  t0 := Elkies28.K28Z007.datum580.translatedRoot
  t1 := Elkies28.K28Z007.datum581.translatedRoot
  t2 := Elkies28.K28Z007.datum582.translatedRoot
  exponent := Elkies28.K28Z007.datum580.exponent
  root0 := Elkies28.K28Z007.datum580.root
  root1 := Elkies28.K28Z007.datum581.root
  root2 := Elkies28.K28Z007.datum582.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨54997, by decide⟩ ⟨54998, by decide⟩ ⟨54999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142805) = [(54997, 2), (54998, 2), (54999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum580 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum581 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum582 ∈ Elkies28.K28C274.rawData := by simp [Elkies28.K28C274.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum580 (mem274 Elkies28.K28Z007.datum580 hm0) ⟨54997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum581 (mem274 Elkies28.K28Z007.datum581 hm1) ⟨54998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum582 (mem274 Elkies28.K28Z007.datum582 hm2) ⟨54999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142805

namespace Row142806
local instance : Fact (Nat.Prime 681883) := ⟨Elkies28.K28Z007.datum585.prime⟩
noncomputable def split : SplitData 681883 where
  t0 := Elkies28.K28Z007.datum585.translatedRoot
  t1 := Elkies28.K28Z007.datum586.translatedRoot
  t2 := Elkies28.K28Z007.datum587.translatedRoot
  exponent := Elkies28.K28Z007.datum585.exponent
  root0 := Elkies28.K28Z007.datum585.root
  root1 := Elkies28.K28Z007.datum586.root
  root2 := Elkies28.K28Z007.datum587.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55002, by decide⟩ ⟨55003, by decide⟩ ⟨55004, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142806) = [(55002, 2), (55003, 2), (55004, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum585 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum586 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum587 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum585 (mem275 Elkies28.K28Z007.datum585 hm0) ⟨55002, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum586 (mem275 Elkies28.K28Z007.datum586 hm1) ⟨55003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum587 (mem275 Elkies28.K28Z007.datum587 hm2) ⟨55004, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142806

namespace Row142807
local instance : Fact (Nat.Prime 681949) := ⟨Elkies28.K28Z007.datum592.prime⟩
noncomputable def split : SplitData 681949 where
  t0 := Elkies28.K28Z007.datum592.translatedRoot
  t1 := Elkies28.K28Z007.datum593.translatedRoot
  t2 := Elkies28.K28Z007.datum594.translatedRoot
  exponent := Elkies28.K28Z007.datum592.exponent
  root0 := Elkies28.K28Z007.datum592.root
  root1 := Elkies28.K28Z007.datum593.root
  root2 := Elkies28.K28Z007.datum594.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55009, by decide⟩ ⟨55010, by decide⟩ ⟨55011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142807) = [(55009, 2), (55010, 2), (55011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum592 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum593 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum594 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum592 (mem275 Elkies28.K28Z007.datum592 hm0) ⟨55009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum593 (mem275 Elkies28.K28Z007.datum593 hm1) ⟨55010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum594 (mem275 Elkies28.K28Z007.datum594 hm2) ⟨55011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142807

namespace Row142808
local instance : Fact (Nat.Prime 681979) := ⟨Elkies28.K28Z007.datum596.prime⟩
noncomputable def split : SplitData 681979 where
  t0 := Elkies28.K28Z007.datum596.translatedRoot
  t1 := Elkies28.K28Z007.datum597.translatedRoot
  t2 := Elkies28.K28Z007.datum598.translatedRoot
  exponent := Elkies28.K28Z007.datum596.exponent
  root0 := Elkies28.K28Z007.datum596.root
  root1 := Elkies28.K28Z007.datum597.root
  root2 := Elkies28.K28Z007.datum598.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55013, by decide⟩ ⟨55014, by decide⟩ ⟨55015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142808) = [(55013, 2), (55014, 2), (55015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum596 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum597 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum598 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum596 (mem275 Elkies28.K28Z007.datum596 hm0) ⟨55013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum597 (mem275 Elkies28.K28Z007.datum597 hm1) ⟨55014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum598 (mem275 Elkies28.K28Z007.datum598 hm2) ⟨55015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142808

namespace Row142809
local instance : Fact (Nat.Prime 681983) := ⟨Elkies28.K28Z007.datum599.prime⟩
noncomputable def split : SplitData 681983 where
  t0 := Elkies28.K28Z007.datum599.translatedRoot
  t1 := Elkies28.K28Z007.datum600.translatedRoot
  t2 := Elkies28.K28Z007.datum601.translatedRoot
  exponent := Elkies28.K28Z007.datum599.exponent
  root0 := Elkies28.K28Z007.datum599.root
  root1 := Elkies28.K28Z007.datum600.root
  root2 := Elkies28.K28Z007.datum601.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55016, by decide⟩ ⟨55017, by decide⟩ ⟨55018, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142809) = [(55016, 2), (55017, 2), (55018, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum599 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum600 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum601 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum599 (mem275 Elkies28.K28Z007.datum599 hm0) ⟨55016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum600 (mem275 Elkies28.K28Z007.datum600 hm1) ⟨55017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum601 (mem275 Elkies28.K28Z007.datum601 hm2) ⟨55018, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142809

namespace Row142810
local instance : Fact (Nat.Prime 682079) := ⟨Elkies28.K28Z007.datum603.prime⟩
noncomputable def split : SplitData 682079 where
  t0 := Elkies28.K28Z007.datum603.translatedRoot
  t1 := Elkies28.K28Z007.datum604.translatedRoot
  t2 := Elkies28.K28Z007.datum605.translatedRoot
  exponent := Elkies28.K28Z007.datum603.exponent
  root0 := Elkies28.K28Z007.datum603.root
  root1 := Elkies28.K28Z007.datum604.root
  root2 := Elkies28.K28Z007.datum605.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55020, by decide⟩ ⟨55021, by decide⟩ ⟨55022, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142810) = [(55020, 2), (55021, 2), (55022, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum603 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum604 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum605 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum603 (mem275 Elkies28.K28Z007.datum603 hm0) ⟨55020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum604 (mem275 Elkies28.K28Z007.datum604 hm1) ⟨55021, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum605 (mem275 Elkies28.K28Z007.datum605 hm2) ⟨55022, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142810

namespace Row142811
local instance : Fact (Nat.Prime 682307) := ⟨Elkies28.K28Z007.datum618.prime⟩
noncomputable def split : SplitData 682307 where
  t0 := Elkies28.K28Z007.datum618.translatedRoot
  t1 := Elkies28.K28Z007.datum619.translatedRoot
  t2 := Elkies28.K28Z007.datum620.translatedRoot
  exponent := Elkies28.K28Z007.datum618.exponent
  root0 := Elkies28.K28Z007.datum618.root
  root1 := Elkies28.K28Z007.datum619.root
  root2 := Elkies28.K28Z007.datum620.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55035, by decide⟩ ⟨55036, by decide⟩ ⟨55037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142811) = [(55035, 2), (55036, 2), (55037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum618 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum619 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum620 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum618 (mem275 Elkies28.K28Z007.datum618 hm0) ⟨55035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum619 (mem275 Elkies28.K28Z007.datum619 hm1) ⟨55036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum620 (mem275 Elkies28.K28Z007.datum620 hm2) ⟨55037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142811

namespace Row142812
local instance : Fact (Nat.Prime 682373) := ⟨Elkies28.K28Z007.datum625.prime⟩
noncomputable def split : SplitData 682373 where
  t0 := Elkies28.K28Z007.datum625.translatedRoot
  t1 := Elkies28.K28Z007.datum626.translatedRoot
  t2 := Elkies28.K28Z007.datum627.translatedRoot
  exponent := Elkies28.K28Z007.datum625.exponent
  root0 := Elkies28.K28Z007.datum625.root
  root1 := Elkies28.K28Z007.datum626.root
  root2 := Elkies28.K28Z007.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55042, by decide⟩ ⟨55043, by decide⟩ ⟨55044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142812) = [(55042, 2), (55043, 2), (55044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum625 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum626 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum627 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum625 (mem275 Elkies28.K28Z007.datum625 hm0) ⟨55042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum626 (mem275 Elkies28.K28Z007.datum626 hm1) ⟨55043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum627 (mem275 Elkies28.K28Z007.datum627 hm2) ⟨55044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142812

namespace Row142813
local instance : Fact (Nat.Prime 682417) := ⟨Elkies28.K28Z007.datum628.prime⟩
noncomputable def split : SplitData 682417 where
  t0 := Elkies28.K28Z007.datum628.translatedRoot
  t1 := Elkies28.K28Z007.datum629.translatedRoot
  t2 := Elkies28.K28Z007.datum630.translatedRoot
  exponent := Elkies28.K28Z007.datum628.exponent
  root0 := Elkies28.K28Z007.datum628.root
  root1 := Elkies28.K28Z007.datum629.root
  root2 := Elkies28.K28Z007.datum630.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55045, by decide⟩ ⟨55046, by decide⟩ ⟨55047, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142813) = [(55045, 2), (55046, 2), (55047, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum628 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum629 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum630 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum628 (mem275 Elkies28.K28Z007.datum628 hm0) ⟨55045, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum629 (mem275 Elkies28.K28Z007.datum629 hm1) ⟨55046, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum630 (mem275 Elkies28.K28Z007.datum630 hm2) ⟨55047, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142813

namespace Row142814
local instance : Fact (Nat.Prime 682421) := ⟨Elkies28.K28Z007.datum631.prime⟩
noncomputable def split : SplitData 682421 where
  t0 := Elkies28.K28Z007.datum631.translatedRoot
  t1 := Elkies28.K28Z007.datum632.translatedRoot
  t2 := Elkies28.K28Z007.datum633.translatedRoot
  exponent := Elkies28.K28Z007.datum631.exponent
  root0 := Elkies28.K28Z007.datum631.root
  root1 := Elkies28.K28Z007.datum632.root
  root2 := Elkies28.K28Z007.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55048, by decide⟩ ⟨55049, by decide⟩ ⟨55050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142814) = [(55048, 2), (55049, 2), (55050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum631 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum632 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum633 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum631 (mem275 Elkies28.K28Z007.datum631 hm0) ⟨55048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum632 (mem275 Elkies28.K28Z007.datum632 hm1) ⟨55049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum633 (mem275 Elkies28.K28Z007.datum633 hm2) ⟨55050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142814

namespace Row142815
local instance : Fact (Nat.Prime 682427) := ⟨Elkies28.K28Z007.datum634.prime⟩
noncomputable def split : SplitData 682427 where
  t0 := Elkies28.K28Z007.datum634.translatedRoot
  t1 := Elkies28.K28Z007.datum635.translatedRoot
  t2 := Elkies28.K28Z007.datum636.translatedRoot
  exponent := Elkies28.K28Z007.datum634.exponent
  root0 := Elkies28.K28Z007.datum634.root
  root1 := Elkies28.K28Z007.datum635.root
  root2 := Elkies28.K28Z007.datum636.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55051, by decide⟩ ⟨55052, by decide⟩ ⟨55053, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142815) = [(55051, 2), (55052, 2), (55053, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum634 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum635 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum636 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum634 (mem275 Elkies28.K28Z007.datum634 hm0) ⟨55051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum635 (mem275 Elkies28.K28Z007.datum635 hm1) ⟨55052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum636 (mem275 Elkies28.K28Z007.datum636 hm2) ⟨55053, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142815

namespace Row142816
local instance : Fact (Nat.Prime 682489) := ⟨Elkies28.K28Z007.datum640.prime⟩
noncomputable def split : SplitData 682489 where
  t0 := Elkies28.K28Z007.datum640.translatedRoot
  t1 := Elkies28.K28Z007.datum641.translatedRoot
  t2 := Elkies28.K28Z007.datum642.translatedRoot
  exponent := Elkies28.K28Z007.datum640.exponent
  root0 := Elkies28.K28Z007.datum640.root
  root1 := Elkies28.K28Z007.datum641.root
  root2 := Elkies28.K28Z007.datum642.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55057, by decide⟩ ⟨55058, by decide⟩ ⟨55059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142816) = [(55057, 2), (55058, 2), (55059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum640 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum641 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum642 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum640 (mem275 Elkies28.K28Z007.datum640 hm0) ⟨55057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum641 (mem275 Elkies28.K28Z007.datum641 hm1) ⟨55058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum642 (mem275 Elkies28.K28Z007.datum642 hm2) ⟨55059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142816

namespace Row142817
local instance : Fact (Nat.Prime 682531) := ⟨Elkies28.K28Z007.datum644.prime⟩
noncomputable def split : SplitData 682531 where
  t0 := Elkies28.K28Z007.datum644.translatedRoot
  t1 := Elkies28.K28Z007.datum645.translatedRoot
  t2 := Elkies28.K28Z007.datum646.translatedRoot
  exponent := Elkies28.K28Z007.datum644.exponent
  root0 := Elkies28.K28Z007.datum644.root
  root1 := Elkies28.K28Z007.datum645.root
  root2 := Elkies28.K28Z007.datum646.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55061, by decide⟩ ⟨55062, by decide⟩ ⟨55063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142817) = [(55061, 2), (55062, 2), (55063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum644 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum645 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum646 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum644 (mem275 Elkies28.K28Z007.datum644 hm0) ⟨55061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum645 (mem275 Elkies28.K28Z007.datum645 hm1) ⟨55062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum646 (mem275 Elkies28.K28Z007.datum646 hm2) ⟨55063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142817

namespace Row142818
local instance : Fact (Nat.Prime 682547) := ⟨Elkies28.K28Z007.datum647.prime⟩
noncomputable def split : SplitData 682547 where
  t0 := Elkies28.K28Z007.datum647.translatedRoot
  t1 := Elkies28.K28Z007.datum648.translatedRoot
  t2 := Elkies28.K28Z007.datum649.translatedRoot
  exponent := Elkies28.K28Z007.datum647.exponent
  root0 := Elkies28.K28Z007.datum647.root
  root1 := Elkies28.K28Z007.datum648.root
  root2 := Elkies28.K28Z007.datum649.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55064, by decide⟩ ⟨55065, by decide⟩ ⟨55066, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142818) = [(55064, 2), (55065, 2), (55066, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum647 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum648 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum649 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum647 (mem275 Elkies28.K28Z007.datum647 hm0) ⟨55064, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum648 (mem275 Elkies28.K28Z007.datum648 hm1) ⟨55065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum649 (mem275 Elkies28.K28Z007.datum649 hm2) ⟨55066, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142818

namespace Row142819
local instance : Fact (Nat.Prime 682607) := ⟨Elkies28.K28Z007.datum650.prime⟩
noncomputable def split : SplitData 682607 where
  t0 := Elkies28.K28Z007.datum650.translatedRoot
  t1 := Elkies28.K28Z007.datum651.translatedRoot
  t2 := Elkies28.K28Z007.datum652.translatedRoot
  exponent := Elkies28.K28Z007.datum650.exponent
  root0 := Elkies28.K28Z007.datum650.root
  root1 := Elkies28.K28Z007.datum651.root
  root2 := Elkies28.K28Z007.datum652.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55067, by decide⟩ ⟨55068, by decide⟩ ⟨55069, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142819) = [(55067, 2), (55068, 2), (55069, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum650 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum651 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum652 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum650 (mem275 Elkies28.K28Z007.datum650 hm0) ⟨55067, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum651 (mem275 Elkies28.K28Z007.datum651 hm1) ⟨55068, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum652 (mem275 Elkies28.K28Z007.datum652 hm2) ⟨55069, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142819

namespace Row142820
local instance : Fact (Nat.Prime 682789) := ⟨Elkies28.K28Z007.datum661.prime⟩
noncomputable def split : SplitData 682789 where
  t0 := Elkies28.K28Z007.datum661.translatedRoot
  t1 := Elkies28.K28Z007.datum662.translatedRoot
  t2 := Elkies28.K28Z007.datum663.translatedRoot
  exponent := Elkies28.K28Z007.datum661.exponent
  root0 := Elkies28.K28Z007.datum661.root
  root1 := Elkies28.K28Z007.datum662.root
  root2 := Elkies28.K28Z007.datum663.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55078, by decide⟩ ⟨55079, by decide⟩ ⟨55080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142820) = [(55078, 2), (55079, 2), (55080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum661 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum662 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum663 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum661 (mem275 Elkies28.K28Z007.datum661 hm0) ⟨55078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum662 (mem275 Elkies28.K28Z007.datum662 hm1) ⟨55079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum663 (mem275 Elkies28.K28Z007.datum663 hm2) ⟨55080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142820

namespace Row142821
local instance : Fact (Nat.Prime 683149) := ⟨Elkies28.K28Z007.datum674.prime⟩
noncomputable def split : SplitData 683149 where
  t0 := Elkies28.K28Z007.datum674.translatedRoot
  t1 := Elkies28.K28Z007.datum675.translatedRoot
  t2 := Elkies28.K28Z007.datum676.translatedRoot
  exponent := Elkies28.K28Z007.datum674.exponent
  root0 := Elkies28.K28Z007.datum674.root
  root1 := Elkies28.K28Z007.datum675.root
  root2 := Elkies28.K28Z007.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55091, by decide⟩ ⟨55092, by decide⟩ ⟨55093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142821) = [(55091, 2), (55092, 2), (55093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum674 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum675 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum676 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum674 (mem275 Elkies28.K28Z007.datum674 hm0) ⟨55091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum675 (mem275 Elkies28.K28Z007.datum675 hm1) ⟨55092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum676 (mem275 Elkies28.K28Z007.datum676 hm2) ⟨55093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142821

namespace Row142822
local instance : Fact (Nat.Prime 683341) := ⟨Elkies28.K28Z007.datum682.prime⟩
noncomputable def split : SplitData 683341 where
  t0 := Elkies28.K28Z007.datum682.translatedRoot
  t1 := Elkies28.K28Z007.datum683.translatedRoot
  t2 := Elkies28.K28Z007.datum684.translatedRoot
  exponent := Elkies28.K28Z007.datum682.exponent
  root0 := Elkies28.K28Z007.datum682.root
  root1 := Elkies28.K28Z007.datum683.root
  root2 := Elkies28.K28Z007.datum684.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55099, by decide⟩ ⟨55100, by decide⟩ ⟨55101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142822) = [(55099, 2), (55100, 2), (55101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum682 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum683 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum684 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum682 (mem275 Elkies28.K28Z007.datum682 hm0) ⟨55099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum683 (mem275 Elkies28.K28Z007.datum683 hm1) ⟨55100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum684 (mem275 Elkies28.K28Z007.datum684 hm2) ⟨55101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142822

namespace Row142823
local instance : Fact (Nat.Prime 683407) := ⟨Elkies28.K28Z007.datum688.prime⟩
noncomputable def split : SplitData 683407 where
  t0 := Elkies28.K28Z007.datum688.translatedRoot
  t1 := Elkies28.K28Z007.datum689.translatedRoot
  t2 := Elkies28.K28Z007.datum690.translatedRoot
  exponent := Elkies28.K28Z007.datum688.exponent
  root0 := Elkies28.K28Z007.datum688.root
  root1 := Elkies28.K28Z007.datum689.root
  root2 := Elkies28.K28Z007.datum690.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55105, by decide⟩ ⟨55106, by decide⟩ ⟨55107, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142823) = [(55105, 2), (55106, 2), (55107, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum688 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum689 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum690 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum688 (mem275 Elkies28.K28Z007.datum688 hm0) ⟨55105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum689 (mem275 Elkies28.K28Z007.datum689 hm1) ⟨55106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum690 (mem275 Elkies28.K28Z007.datum690 hm2) ⟨55107, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142823

namespace Row142824
local instance : Fact (Nat.Prime 683471) := ⟨Elkies28.K28Z007.datum693.prime⟩
noncomputable def split : SplitData 683471 where
  t0 := Elkies28.K28Z007.datum693.translatedRoot
  t1 := Elkies28.K28Z007.datum694.translatedRoot
  t2 := Elkies28.K28Z007.datum695.translatedRoot
  exponent := Elkies28.K28Z007.datum693.exponent
  root0 := Elkies28.K28Z007.datum693.root
  root1 := Elkies28.K28Z007.datum694.root
  root2 := Elkies28.K28Z007.datum695.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55110, by decide⟩ ⟨55111, by decide⟩ ⟨55112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142824) = [(55110, 2), (55111, 2), (55112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum693 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum694 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum695 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum693 (mem275 Elkies28.K28Z007.datum693 hm0) ⟨55110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum694 (mem275 Elkies28.K28Z007.datum694 hm1) ⟨55111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum695 (mem275 Elkies28.K28Z007.datum695 hm2) ⟨55112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142824

namespace Row142825
local instance : Fact (Nat.Prime 683477) := ⟨Elkies28.K28Z007.datum696.prime⟩
noncomputable def split : SplitData 683477 where
  t0 := Elkies28.K28Z007.datum696.translatedRoot
  t1 := Elkies28.K28Z007.datum697.translatedRoot
  t2 := Elkies28.K28Z007.datum698.translatedRoot
  exponent := Elkies28.K28Z007.datum696.exponent
  root0 := Elkies28.K28Z007.datum696.root
  root1 := Elkies28.K28Z007.datum697.root
  root2 := Elkies28.K28Z007.datum698.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55113, by decide⟩ ⟨55114, by decide⟩ ⟨55115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142825) = [(55113, 2), (55114, 2), (55115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum696 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum697 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum698 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum696 (mem275 Elkies28.K28Z007.datum696 hm0) ⟨55113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum697 (mem275 Elkies28.K28Z007.datum697 hm1) ⟨55114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum698 (mem275 Elkies28.K28Z007.datum698 hm2) ⟨55115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142825

namespace Row142826
local instance : Fact (Nat.Prime 683483) := ⟨Elkies28.K28Z007.datum699.prime⟩
noncomputable def split : SplitData 683483 where
  t0 := Elkies28.K28Z007.datum699.translatedRoot
  t1 := Elkies28.K28Z007.datum700.translatedRoot
  t2 := Elkies28.K28Z007.datum701.translatedRoot
  exponent := Elkies28.K28Z007.datum699.exponent
  root0 := Elkies28.K28Z007.datum699.root
  root1 := Elkies28.K28Z007.datum700.root
  root2 := Elkies28.K28Z007.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55116, by decide⟩ ⟨55117, by decide⟩ ⟨55118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142826) = [(55116, 2), (55117, 2), (55118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum699 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum700 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum701 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum699 (mem275 Elkies28.K28Z007.datum699 hm0) ⟨55116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum700 (mem275 Elkies28.K28Z007.datum700 hm1) ⟨55117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum701 (mem275 Elkies28.K28Z007.datum701 hm2) ⟨55118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142826

namespace Row142827
local instance : Fact (Nat.Prime 683807) := ⟨Elkies28.K28Z007.datum716.prime⟩
noncomputable def split : SplitData 683807 where
  t0 := Elkies28.K28Z007.datum716.translatedRoot
  t1 := Elkies28.K28Z007.datum717.translatedRoot
  t2 := Elkies28.K28Z007.datum718.translatedRoot
  exponent := Elkies28.K28Z007.datum716.exponent
  root0 := Elkies28.K28Z007.datum716.root
  root1 := Elkies28.K28Z007.datum717.root
  root2 := Elkies28.K28Z007.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55133, by decide⟩ ⟨55134, by decide⟩ ⟨55135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142827) = [(55133, 2), (55134, 2), (55135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum716 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum717 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum718 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum716 (mem275 Elkies28.K28Z007.datum716 hm0) ⟨55133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum717 (mem275 Elkies28.K28Z007.datum717 hm1) ⟨55134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum718 (mem275 Elkies28.K28Z007.datum718 hm2) ⟨55135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142827

namespace Row142828
local instance : Fact (Nat.Prime 683819) := ⟨Elkies28.K28Z007.datum719.prime⟩
noncomputable def split : SplitData 683819 where
  t0 := Elkies28.K28Z007.datum719.translatedRoot
  t1 := Elkies28.K28Z007.datum720.translatedRoot
  t2 := Elkies28.K28Z007.datum721.translatedRoot
  exponent := Elkies28.K28Z007.datum719.exponent
  root0 := Elkies28.K28Z007.datum719.root
  root1 := Elkies28.K28Z007.datum720.root
  root2 := Elkies28.K28Z007.datum721.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55136, by decide⟩ ⟨55137, by decide⟩ ⟨55138, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142828) = [(55136, 2), (55137, 2), (55138, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum719 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum720 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum721 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum719 (mem275 Elkies28.K28Z007.datum719 hm0) ⟨55136, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum720 (mem275 Elkies28.K28Z007.datum720 hm1) ⟨55137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum721 (mem275 Elkies28.K28Z007.datum721 hm2) ⟨55138, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142828

namespace Row142829
local instance : Fact (Nat.Prime 683863) := ⟨Elkies28.K28Z007.datum727.prime⟩
noncomputable def split : SplitData 683863 where
  t0 := Elkies28.K28Z007.datum727.translatedRoot
  t1 := Elkies28.K28Z007.datum728.translatedRoot
  t2 := Elkies28.K28Z007.datum729.translatedRoot
  exponent := Elkies28.K28Z007.datum727.exponent
  root0 := Elkies28.K28Z007.datum727.root
  root1 := Elkies28.K28Z007.datum728.root
  root2 := Elkies28.K28Z007.datum729.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55144, by decide⟩ ⟨55145, by decide⟩ ⟨55146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142829) = [(55144, 2), (55145, 2), (55146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum727 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum728 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum729 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum727 (mem275 Elkies28.K28Z007.datum727 hm0) ⟨55144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum728 (mem275 Elkies28.K28Z007.datum728 hm1) ⟨55145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum729 (mem275 Elkies28.K28Z007.datum729 hm2) ⟨55146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142829

namespace Row142830
local instance : Fact (Nat.Prime 683887) := ⟨Elkies28.K28Z007.datum731.prime⟩
noncomputable def split : SplitData 683887 where
  t0 := Elkies28.K28Z007.datum731.translatedRoot
  t1 := Elkies28.K28Z007.datum732.translatedRoot
  t2 := Elkies28.K28Z007.datum733.translatedRoot
  exponent := Elkies28.K28Z007.datum731.exponent
  root0 := Elkies28.K28Z007.datum731.root
  root1 := Elkies28.K28Z007.datum732.root
  root2 := Elkies28.K28Z007.datum733.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55148, by decide⟩ ⟨55149, by decide⟩ ⟨55150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142830) = [(55148, 2), (55149, 2), (55150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum731 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum732 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum733 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum731 (mem275 Elkies28.K28Z007.datum731 hm0) ⟨55148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum732 (mem275 Elkies28.K28Z007.datum732 hm1) ⟨55149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum733 (mem275 Elkies28.K28Z007.datum733 hm2) ⟨55150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142830

namespace Row142831
local instance : Fact (Nat.Prime 684053) := ⟨Elkies28.K28Z007.datum743.prime⟩
noncomputable def split : SplitData 684053 where
  t0 := Elkies28.K28Z007.datum743.translatedRoot
  t1 := Elkies28.K28Z007.datum744.translatedRoot
  t2 := Elkies28.K28Z007.datum745.translatedRoot
  exponent := Elkies28.K28Z007.datum743.exponent
  root0 := Elkies28.K28Z007.datum743.root
  root1 := Elkies28.K28Z007.datum744.root
  root2 := Elkies28.K28Z007.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55160, by decide⟩ ⟨55161, by decide⟩ ⟨55162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142831) = [(55160, 2), (55161, 2), (55162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum743 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum744 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum745 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum743 (mem275 Elkies28.K28Z007.datum743 hm0) ⟨55160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum744 (mem275 Elkies28.K28Z007.datum744 hm1) ⟨55161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum745 (mem275 Elkies28.K28Z007.datum745 hm2) ⟨55162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142831

namespace Row142832
local instance : Fact (Nat.Prime 684191) := ⟨Elkies28.K28Z007.datum754.prime⟩
noncomputable def split : SplitData 684191 where
  t0 := Elkies28.K28Z007.datum754.translatedRoot
  t1 := Elkies28.K28Z007.datum755.translatedRoot
  t2 := Elkies28.K28Z007.datum756.translatedRoot
  exponent := Elkies28.K28Z007.datum754.exponent
  root0 := Elkies28.K28Z007.datum754.root
  root1 := Elkies28.K28Z007.datum755.root
  root2 := Elkies28.K28Z007.datum756.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55171, by decide⟩ ⟨55172, by decide⟩ ⟨55173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142832) = [(55171, 2), (55172, 2), (55173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum754 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum755 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum756 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum754 (mem275 Elkies28.K28Z007.datum754 hm0) ⟨55171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum755 (mem275 Elkies28.K28Z007.datum755 hm1) ⟨55172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum756 (mem275 Elkies28.K28Z007.datum756 hm2) ⟨55173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142832

namespace Row142833
local instance : Fact (Nat.Prime 684217) := ⟨Elkies28.K28Z007.datum757.prime⟩
noncomputable def split : SplitData 684217 where
  t0 := Elkies28.K28Z007.datum757.translatedRoot
  t1 := Elkies28.K28Z007.datum758.translatedRoot
  t2 := Elkies28.K28Z007.datum759.translatedRoot
  exponent := Elkies28.K28Z007.datum757.exponent
  root0 := Elkies28.K28Z007.datum757.root
  root1 := Elkies28.K28Z007.datum758.root
  root2 := Elkies28.K28Z007.datum759.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55174, by decide⟩ ⟨55175, by decide⟩ ⟨55176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142833) = [(55174, 2), (55175, 2), (55176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum757 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum758 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum759 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum757 (mem275 Elkies28.K28Z007.datum757 hm0) ⟨55174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum758 (mem275 Elkies28.K28Z007.datum758 hm1) ⟨55175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum759 (mem275 Elkies28.K28Z007.datum759 hm2) ⟨55176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142833

namespace Row142834
local instance : Fact (Nat.Prime 684311) := ⟨Elkies28.K28Z007.datum761.prime⟩
noncomputable def split : SplitData 684311 where
  t0 := Elkies28.K28Z007.datum761.translatedRoot
  t1 := Elkies28.K28Z007.datum762.translatedRoot
  t2 := Elkies28.K28Z007.datum763.translatedRoot
  exponent := Elkies28.K28Z007.datum761.exponent
  root0 := Elkies28.K28Z007.datum761.root
  root1 := Elkies28.K28Z007.datum762.root
  root2 := Elkies28.K28Z007.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55178, by decide⟩ ⟨55179, by decide⟩ ⟨55180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142834) = [(55178, 2), (55179, 2), (55180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum761 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum762 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum763 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum761 (mem275 Elkies28.K28Z007.datum761 hm0) ⟨55178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum762 (mem275 Elkies28.K28Z007.datum762 hm1) ⟨55179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum763 (mem275 Elkies28.K28Z007.datum763 hm2) ⟨55180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142834

namespace Row142835
local instance : Fact (Nat.Prime 684451) := ⟨Elkies28.K28Z007.datum771.prime⟩
noncomputable def split : SplitData 684451 where
  t0 := Elkies28.K28Z007.datum771.translatedRoot
  t1 := Elkies28.K28Z007.datum772.translatedRoot
  t2 := Elkies28.K28Z007.datum773.translatedRoot
  exponent := Elkies28.K28Z007.datum771.exponent
  root0 := Elkies28.K28Z007.datum771.root
  root1 := Elkies28.K28Z007.datum772.root
  root2 := Elkies28.K28Z007.datum773.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55188, by decide⟩ ⟨55189, by decide⟩ ⟨55190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142835) = [(55188, 2), (55189, 2), (55190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum771 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum772 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum773 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum771 (mem275 Elkies28.K28Z007.datum771 hm0) ⟨55188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum772 (mem275 Elkies28.K28Z007.datum772 hm1) ⟨55189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum773 (mem275 Elkies28.K28Z007.datum773 hm2) ⟨55190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142835

namespace Row142836
local instance : Fact (Nat.Prime 684493) := ⟨Elkies28.K28Z007.datum776.prime⟩
noncomputable def split : SplitData 684493 where
  t0 := Elkies28.K28Z007.datum776.translatedRoot
  t1 := Elkies28.K28Z007.datum777.translatedRoot
  t2 := Elkies28.K28Z007.datum778.translatedRoot
  exponent := Elkies28.K28Z007.datum776.exponent
  root0 := Elkies28.K28Z007.datum776.root
  root1 := Elkies28.K28Z007.datum777.root
  root2 := Elkies28.K28Z007.datum778.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55193, by decide⟩ ⟨55194, by decide⟩ ⟨55195, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142836) = [(55193, 2), (55194, 2), (55195, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum776 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum777 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum778 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum776 (mem275 Elkies28.K28Z007.datum776 hm0) ⟨55193, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum777 (mem275 Elkies28.K28Z007.datum777 hm1) ⟨55194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum778 (mem275 Elkies28.K28Z007.datum778 hm2) ⟨55195, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142836

namespace Row142837
local instance : Fact (Nat.Prime 684527) := ⟨Elkies28.K28Z007.datum779.prime⟩
noncomputable def split : SplitData 684527 where
  t0 := Elkies28.K28Z007.datum779.translatedRoot
  t1 := Elkies28.K28Z007.datum780.translatedRoot
  t2 := Elkies28.K28Z007.datum781.translatedRoot
  exponent := Elkies28.K28Z007.datum779.exponent
  root0 := Elkies28.K28Z007.datum779.root
  root1 := Elkies28.K28Z007.datum780.root
  root2 := Elkies28.K28Z007.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55196, by decide⟩ ⟨55197, by decide⟩ ⟨55198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142837) = [(55196, 2), (55197, 2), (55198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum779 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum780 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum781 ∈ Elkies28.K28C275.rawData := by simp [Elkies28.K28C275.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum779 (mem275 Elkies28.K28Z007.datum779 hm0) ⟨55196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum780 (mem275 Elkies28.K28Z007.datum780 hm1) ⟨55197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum781 (mem275 Elkies28.K28Z007.datum781 hm2) ⟨55198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142837

namespace Row142838
local instance : Fact (Nat.Prime 684559) := ⟨Elkies28.K28Z007.datum783.prime⟩
noncomputable def split : SplitData 684559 where
  t0 := Elkies28.K28Z007.datum783.translatedRoot
  t1 := Elkies28.K28Z007.datum784.translatedRoot
  t2 := Elkies28.K28Z007.datum785.translatedRoot
  exponent := Elkies28.K28Z007.datum783.exponent
  root0 := Elkies28.K28Z007.datum783.root
  root1 := Elkies28.K28Z007.datum784.root
  root2 := Elkies28.K28Z007.datum785.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55200, by decide⟩ ⟨55201, by decide⟩ ⟨55202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142838) = [(55200, 2), (55201, 2), (55202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum783 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum784 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum785 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum783 (mem276 Elkies28.K28Z007.datum783 hm0) ⟨55200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum784 (mem276 Elkies28.K28Z007.datum784 hm1) ⟨55201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum785 (mem276 Elkies28.K28Z007.datum785 hm2) ⟨55202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142838

namespace Row142839
local instance : Fact (Nat.Prime 684767) := ⟨Elkies28.K28Z007.datum795.prime⟩
noncomputable def split : SplitData 684767 where
  t0 := Elkies28.K28Z007.datum795.translatedRoot
  t1 := Elkies28.K28Z007.datum796.translatedRoot
  t2 := Elkies28.K28Z007.datum797.translatedRoot
  exponent := Elkies28.K28Z007.datum795.exponent
  root0 := Elkies28.K28Z007.datum795.root
  root1 := Elkies28.K28Z007.datum796.root
  root2 := Elkies28.K28Z007.datum797.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55212, by decide⟩ ⟨55213, by decide⟩ ⟨55214, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142839) = [(55212, 2), (55213, 2), (55214, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum795 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum796 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum797 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum795 (mem276 Elkies28.K28Z007.datum795 hm0) ⟨55212, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum796 (mem276 Elkies28.K28Z007.datum796 hm1) ⟨55213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum797 (mem276 Elkies28.K28Z007.datum797 hm2) ⟨55214, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142839

namespace Row142840
local instance : Fact (Nat.Prime 684809) := ⟨Elkies28.K28Z007.datum800.prime⟩
noncomputable def split : SplitData 684809 where
  t0 := Elkies28.K28Z007.datum800.translatedRoot
  t1 := Elkies28.K28Z007.datum801.translatedRoot
  t2 := Elkies28.K28Z007.datum802.translatedRoot
  exponent := Elkies28.K28Z007.datum800.exponent
  root0 := Elkies28.K28Z007.datum800.root
  root1 := Elkies28.K28Z007.datum801.root
  root2 := Elkies28.K28Z007.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55217, by decide⟩ ⟨55218, by decide⟩ ⟨55219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142840) = [(55217, 2), (55218, 2), (55219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum800 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum801 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum802 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum800 (mem276 Elkies28.K28Z007.datum800 hm0) ⟨55217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum801 (mem276 Elkies28.K28Z007.datum801 hm1) ⟨55218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum802 (mem276 Elkies28.K28Z007.datum802 hm2) ⟨55219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142840

namespace Row142841
local instance : Fact (Nat.Prime 684923) := ⟨Elkies28.K28Z007.datum807.prime⟩
noncomputable def split : SplitData 684923 where
  t0 := Elkies28.K28Z007.datum807.translatedRoot
  t1 := Elkies28.K28Z007.datum808.translatedRoot
  t2 := Elkies28.K28Z007.datum809.translatedRoot
  exponent := Elkies28.K28Z007.datum807.exponent
  root0 := Elkies28.K28Z007.datum807.root
  root1 := Elkies28.K28Z007.datum808.root
  root2 := Elkies28.K28Z007.datum809.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55224, by decide⟩ ⟨55225, by decide⟩ ⟨55226, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142841) = [(55224, 2), (55225, 2), (55226, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum807 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum808 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum809 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum807 (mem276 Elkies28.K28Z007.datum807 hm0) ⟨55224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum808 (mem276 Elkies28.K28Z007.datum808 hm1) ⟨55225, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum809 (mem276 Elkies28.K28Z007.datum809 hm2) ⟨55226, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142841

namespace Row142842
local instance : Fact (Nat.Prime 684949) := ⟨Elkies28.K28Z007.datum810.prime⟩
noncomputable def split : SplitData 684949 where
  t0 := Elkies28.K28Z007.datum810.translatedRoot
  t1 := Elkies28.K28Z007.datum811.translatedRoot
  t2 := Elkies28.K28Z007.datum812.translatedRoot
  exponent := Elkies28.K28Z007.datum810.exponent
  root0 := Elkies28.K28Z007.datum810.root
  root1 := Elkies28.K28Z007.datum811.root
  root2 := Elkies28.K28Z007.datum812.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55227, by decide⟩ ⟨55228, by decide⟩ ⟨55229, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142842) = [(55227, 2), (55228, 2), (55229, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum810 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum811 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum812 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum810 (mem276 Elkies28.K28Z007.datum810 hm0) ⟨55227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum811 (mem276 Elkies28.K28Z007.datum811 hm1) ⟨55228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum812 (mem276 Elkies28.K28Z007.datum812 hm2) ⟨55229, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142842

namespace Row142843
local instance : Fact (Nat.Prime 685001) := ⟨Elkies28.K28Z007.datum815.prime⟩
noncomputable def split : SplitData 685001 where
  t0 := Elkies28.K28Z007.datum815.translatedRoot
  t1 := Elkies28.K28Z007.datum816.translatedRoot
  t2 := Elkies28.K28Z007.datum817.translatedRoot
  exponent := Elkies28.K28Z007.datum815.exponent
  root0 := Elkies28.K28Z007.datum815.root
  root1 := Elkies28.K28Z007.datum816.root
  root2 := Elkies28.K28Z007.datum817.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55232, by decide⟩ ⟨55233, by decide⟩ ⟨55234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142843) = [(55232, 2), (55233, 2), (55234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum815 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum816 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum817 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum815 (mem276 Elkies28.K28Z007.datum815 hm0) ⟨55232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum816 (mem276 Elkies28.K28Z007.datum816 hm1) ⟨55233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum817 (mem276 Elkies28.K28Z007.datum817 hm2) ⟨55234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142843

namespace Row142844
local instance : Fact (Nat.Prime 685103) := ⟨Elkies28.K28Z007.datum823.prime⟩
noncomputable def split : SplitData 685103 where
  t0 := Elkies28.K28Z007.datum823.translatedRoot
  t1 := Elkies28.K28Z007.datum824.translatedRoot
  t2 := Elkies28.K28Z007.datum825.translatedRoot
  exponent := Elkies28.K28Z007.datum823.exponent
  root0 := Elkies28.K28Z007.datum823.root
  root1 := Elkies28.K28Z007.datum824.root
  root2 := Elkies28.K28Z007.datum825.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55240, by decide⟩ ⟨55241, by decide⟩ ⟨55242, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142844) = [(55240, 2), (55241, 2), (55242, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum823 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum824 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum825 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum823 (mem276 Elkies28.K28Z007.datum823 hm0) ⟨55240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum824 (mem276 Elkies28.K28Z007.datum824 hm1) ⟨55241, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum825 (mem276 Elkies28.K28Z007.datum825 hm2) ⟨55242, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142844

namespace Row142845
local instance : Fact (Nat.Prime 685177) := ⟨Elkies28.K28Z007.datum827.prime⟩
noncomputable def split : SplitData 685177 where
  t0 := Elkies28.K28Z007.datum827.translatedRoot
  t1 := Elkies28.K28Z007.datum828.translatedRoot
  t2 := Elkies28.K28Z007.datum829.translatedRoot
  exponent := Elkies28.K28Z007.datum827.exponent
  root0 := Elkies28.K28Z007.datum827.root
  root1 := Elkies28.K28Z007.datum828.root
  root2 := Elkies28.K28Z007.datum829.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55244, by decide⟩ ⟨55245, by decide⟩ ⟨55246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142845) = [(55244, 2), (55245, 2), (55246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum827 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum828 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum829 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum827 (mem276 Elkies28.K28Z007.datum827 hm0) ⟨55244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum828 (mem276 Elkies28.K28Z007.datum828 hm1) ⟨55245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum829 (mem276 Elkies28.K28Z007.datum829 hm2) ⟨55246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142845

namespace Row142846
local instance : Fact (Nat.Prime 685199) := ⟨Elkies28.K28Z007.datum830.prime⟩
noncomputable def split : SplitData 685199 where
  t0 := Elkies28.K28Z007.datum830.translatedRoot
  t1 := Elkies28.K28Z007.datum831.translatedRoot
  t2 := Elkies28.K28Z007.datum832.translatedRoot
  exponent := Elkies28.K28Z007.datum830.exponent
  root0 := Elkies28.K28Z007.datum830.root
  root1 := Elkies28.K28Z007.datum831.root
  root2 := Elkies28.K28Z007.datum832.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55247, by decide⟩ ⟨55248, by decide⟩ ⟨55249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142846) = [(55247, 2), (55248, 2), (55249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum830 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum831 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum832 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum830 (mem276 Elkies28.K28Z007.datum830 hm0) ⟨55247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum831 (mem276 Elkies28.K28Z007.datum831 hm1) ⟨55248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum832 (mem276 Elkies28.K28Z007.datum832 hm2) ⟨55249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142846

namespace Row142847
local instance : Fact (Nat.Prime 685369) := ⟨Elkies28.K28Z007.datum839.prime⟩
noncomputable def split : SplitData 685369 where
  t0 := Elkies28.K28Z007.datum839.translatedRoot
  t1 := Elkies28.K28Z007.datum840.translatedRoot
  t2 := Elkies28.K28Z007.datum841.translatedRoot
  exponent := Elkies28.K28Z007.datum839.exponent
  root0 := Elkies28.K28Z007.datum839.root
  root1 := Elkies28.K28Z007.datum840.root
  root2 := Elkies28.K28Z007.datum841.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 142847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨55256, by decide⟩ ⟨55257, by decide⟩ ⟨55258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 142847) = [(55256, 2), (55257, 2), (55258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum839 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum840 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z007.datum841 ∈ Elkies28.K28C276.rawData := by simp [Elkies28.K28C276.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z007.datum839 (mem276 Elkies28.K28Z007.datum839 hm0) ⟨55256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum840 (mem276 Elkies28.K28Z007.datum840 hm1) ⟨55257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z007.datum841 (mem276 Elkies28.K28Z007.datum841 hm2) ⟨55258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row142847

def part000 : List (Fin 149155) := [rowFin 142748, rowFin 142749, rowFin 142750, rowFin 142751, rowFin 142752, rowFin 142753, rowFin 142754, rowFin 142755, rowFin 142756, rowFin 142757]

def part001 : List (Fin 149155) := [rowFin 142758, rowFin 142759, rowFin 142760, rowFin 142761, rowFin 142762, rowFin 142763, rowFin 142764, rowFin 142765, rowFin 142766, rowFin 142767]

def part002 : List (Fin 149155) := [rowFin 142768, rowFin 142769, rowFin 142770, rowFin 142771, rowFin 142772, rowFin 142773, rowFin 142774, rowFin 142775, rowFin 142776, rowFin 142777]

def part003 : List (Fin 149155) := [rowFin 142778, rowFin 142779, rowFin 142780, rowFin 142781, rowFin 142782, rowFin 142783, rowFin 142784, rowFin 142785, rowFin 142786, rowFin 142787]

def part004 : List (Fin 149155) := [rowFin 142788, rowFin 142789, rowFin 142790, rowFin 142791, rowFin 142792, rowFin 142793, rowFin 142794, rowFin 142795, rowFin 142796, rowFin 142797]

def part005 : List (Fin 149155) := [rowFin 142798, rowFin 142799, rowFin 142800, rowFin 142801, rowFin 142802, rowFin 142803, rowFin 142804, rowFin 142805, rowFin 142806, rowFin 142807]

def part006 : List (Fin 149155) := [rowFin 142808, rowFin 142809, rowFin 142810, rowFin 142811, rowFin 142812, rowFin 142813, rowFin 142814, rowFin 142815, rowFin 142816, rowFin 142817]

def part007 : List (Fin 149155) := [rowFin 142818, rowFin 142819, rowFin 142820, rowFin 142821, rowFin 142822, rowFin 142823, rowFin 142824, rowFin 142825, rowFin 142826, rowFin 142827]

def part008 : List (Fin 149155) := [rowFin 142828, rowFin 142829, rowFin 142830, rowFin 142831, rowFin 142832, rowFin 142833, rowFin 142834, rowFin 142835, rowFin 142836, rowFin 142837]

def part009 : List (Fin 149155) := [rowFin 142838, rowFin 142839, rowFin 142840, rowFin 142841, rowFin 142842, rowFin 142843, rowFin 142844, rowFin 142845, rowFin 142846, rowFin 142847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142748.done (And.intro Row142749.done (And.intro Row142750.done (And.intro Row142751.done (And.intro Row142752.done (And.intro Row142753.done (And.intro Row142754.done (And.intro Row142755.done (And.intro Row142756.done (Row142757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142758.done (And.intro Row142759.done (And.intro Row142760.done (And.intro Row142761.done (And.intro Row142762.done (And.intro Row142763.done (And.intro Row142764.done (And.intro Row142765.done (And.intro Row142766.done (Row142767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142768.done (And.intro Row142769.done (And.intro Row142770.done (And.intro Row142771.done (And.intro Row142772.done (And.intro Row142773.done (And.intro Row142774.done (And.intro Row142775.done (And.intro Row142776.done (Row142777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142778.done (And.intro Row142779.done (And.intro Row142780.done (And.intro Row142781.done (And.intro Row142782.done (And.intro Row142783.done (And.intro Row142784.done (And.intro Row142785.done (And.intro Row142786.done (Row142787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142788.done (And.intro Row142789.done (And.intro Row142790.done (And.intro Row142791.done (And.intro Row142792.done (And.intro Row142793.done (And.intro Row142794.done (And.intro Row142795.done (And.intro Row142796.done (Row142797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142798.done (And.intro Row142799.done (And.intro Row142800.done (And.intro Row142801.done (And.intro Row142802.done (And.intro Row142803.done (And.intro Row142804.done (And.intro Row142805.done (And.intro Row142806.done (Row142807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142808.done (And.intro Row142809.done (And.intro Row142810.done (And.intro Row142811.done (And.intro Row142812.done (And.intro Row142813.done (And.intro Row142814.done (And.intro Row142815.done (And.intro Row142816.done (Row142817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142818.done (And.intro Row142819.done (And.intro Row142820.done (And.intro Row142821.done (And.intro Row142822.done (And.intro Row142823.done (And.intro Row142824.done (And.intro Row142825.done (And.intro Row142826.done (Row142827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142828.done (And.intro Row142829.done (And.intro Row142830.done (And.intro Row142831.done (And.intro Row142832.done (And.intro Row142833.done (And.intro Row142834.done (And.intro Row142835.done (And.intro Row142836.done (Row142837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row142838.done (And.intro Row142839.done (And.intro Row142840.done (And.intro Row142841.done (And.intro Row142842.done (And.intro Row142843.done (And.intro Row142844.done (And.intro Row142845.done (And.intro Row142846.done (Row142847.done)))))))))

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
end Elkies28.ScalarShards.G092
