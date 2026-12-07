import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z010

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G097
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem288 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C288.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))

private lemma mem289 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C289.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

private lemma mem290 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C290.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem291 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C291.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

namespace Row143248
local instance : Fact (Nat.Prime 717449) := ⟨Elkies28.K28Z010.datum254.prime⟩
noncomputable def split : SplitData 717449 where
  t0 := Elkies28.K28Z010.datum254.translatedRoot
  t1 := Elkies28.K28Z010.datum255.translatedRoot
  t2 := Elkies28.K28Z010.datum256.translatedRoot
  exponent := Elkies28.K28Z010.datum254.exponent
  root0 := Elkies28.K28Z010.datum254.root
  root1 := Elkies28.K28Z010.datum255.root
  root2 := Elkies28.K28Z010.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143248)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57671, by decide⟩ ⟨57672, by decide⟩ ⟨57673, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143248) = [(57671, 2), (57672, 2), (57673, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum254 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum255 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum256 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum254 (mem288 Elkies28.K28Z010.datum254 hm0) ⟨57671, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum255 (mem288 Elkies28.K28Z010.datum255 hm1) ⟨57672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum256 (mem288 Elkies28.K28Z010.datum256 hm2) ⟨57673, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143248

namespace Row143249
local instance : Fact (Nat.Prime 717463) := ⟨Elkies28.K28Z010.datum257.prime⟩
noncomputable def split : SplitData 717463 where
  t0 := Elkies28.K28Z010.datum257.translatedRoot
  t1 := Elkies28.K28Z010.datum258.translatedRoot
  t2 := Elkies28.K28Z010.datum259.translatedRoot
  exponent := Elkies28.K28Z010.datum257.exponent
  root0 := Elkies28.K28Z010.datum257.root
  root1 := Elkies28.K28Z010.datum258.root
  root2 := Elkies28.K28Z010.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143249)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57674, by decide⟩ ⟨57675, by decide⟩ ⟨57676, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143249) = [(57674, 2), (57675, 2), (57676, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum257 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum258 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum259 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum257 (mem288 Elkies28.K28Z010.datum257 hm0) ⟨57674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum258 (mem288 Elkies28.K28Z010.datum258 hm1) ⟨57675, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum259 (mem288 Elkies28.K28Z010.datum259 hm2) ⟨57676, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143249

namespace Row143250
local instance : Fact (Nat.Prime 717533) := ⟨Elkies28.K28Z010.datum262.prime⟩
noncomputable def split : SplitData 717533 where
  t0 := Elkies28.K28Z010.datum262.translatedRoot
  t1 := Elkies28.K28Z010.datum263.translatedRoot
  t2 := Elkies28.K28Z010.datum264.translatedRoot
  exponent := Elkies28.K28Z010.datum262.exponent
  root0 := Elkies28.K28Z010.datum262.root
  root1 := Elkies28.K28Z010.datum263.root
  root2 := Elkies28.K28Z010.datum264.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143250)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57679, by decide⟩ ⟨57680, by decide⟩ ⟨57681, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143250) = [(57679, 2), (57680, 2), (57681, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum262 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum263 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum264 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum262 (mem288 Elkies28.K28Z010.datum262 hm0) ⟨57679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum263 (mem288 Elkies28.K28Z010.datum263 hm1) ⟨57680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum264 (mem288 Elkies28.K28Z010.datum264 hm2) ⟨57681, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143250

namespace Row143251
local instance : Fact (Nat.Prime 717719) := ⟨Elkies28.K28Z010.datum274.prime⟩
noncomputable def split : SplitData 717719 where
  t0 := Elkies28.K28Z010.datum274.translatedRoot
  t1 := Elkies28.K28Z010.datum275.translatedRoot
  t2 := Elkies28.K28Z010.datum276.translatedRoot
  exponent := Elkies28.K28Z010.datum274.exponent
  root0 := Elkies28.K28Z010.datum274.root
  root1 := Elkies28.K28Z010.datum275.root
  root2 := Elkies28.K28Z010.datum276.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143251)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57691, by decide⟩ ⟨57692, by decide⟩ ⟨57693, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143251) = [(57691, 2), (57692, 2), (57693, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum274 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum275 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum276 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum274 (mem288 Elkies28.K28Z010.datum274 hm0) ⟨57691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum275 (mem288 Elkies28.K28Z010.datum275 hm1) ⟨57692, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum276 (mem288 Elkies28.K28Z010.datum276 hm2) ⟨57693, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143251

namespace Row143252
local instance : Fact (Nat.Prime 717817) := ⟨Elkies28.K28Z010.datum278.prime⟩
noncomputable def split : SplitData 717817 where
  t0 := Elkies28.K28Z010.datum278.translatedRoot
  t1 := Elkies28.K28Z010.datum279.translatedRoot
  t2 := Elkies28.K28Z010.datum280.translatedRoot
  exponent := Elkies28.K28Z010.datum278.exponent
  root0 := Elkies28.K28Z010.datum278.root
  root1 := Elkies28.K28Z010.datum279.root
  root2 := Elkies28.K28Z010.datum280.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143252)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57695, by decide⟩ ⟨57696, by decide⟩ ⟨57697, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143252) = [(57695, 2), (57696, 2), (57697, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum278 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum279 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum280 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum278 (mem288 Elkies28.K28Z010.datum278 hm0) ⟨57695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum279 (mem288 Elkies28.K28Z010.datum279 hm1) ⟨57696, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum280 (mem288 Elkies28.K28Z010.datum280 hm2) ⟨57697, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143252

namespace Row143253
local instance : Fact (Nat.Prime 718139) := ⟨Elkies28.K28Z010.datum292.prime⟩
noncomputable def split : SplitData 718139 where
  t0 := Elkies28.K28Z010.datum292.translatedRoot
  t1 := Elkies28.K28Z010.datum293.translatedRoot
  t2 := Elkies28.K28Z010.datum294.translatedRoot
  exponent := Elkies28.K28Z010.datum292.exponent
  root0 := Elkies28.K28Z010.datum292.root
  root1 := Elkies28.K28Z010.datum293.root
  root2 := Elkies28.K28Z010.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143253)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57709, by decide⟩ ⟨57710, by decide⟩ ⟨57711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143253) = [(57709, 2), (57710, 2), (57711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum292 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum293 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum294 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum292 (mem288 Elkies28.K28Z010.datum292 hm0) ⟨57709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum293 (mem288 Elkies28.K28Z010.datum293 hm1) ⟨57710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum294 (mem288 Elkies28.K28Z010.datum294 hm2) ⟨57711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143253

namespace Row143254
local instance : Fact (Nat.Prime 718163) := ⟨Elkies28.K28Z010.datum295.prime⟩
noncomputable def split : SplitData 718163 where
  t0 := Elkies28.K28Z010.datum295.translatedRoot
  t1 := Elkies28.K28Z010.datum296.translatedRoot
  t2 := Elkies28.K28Z010.datum297.translatedRoot
  exponent := Elkies28.K28Z010.datum295.exponent
  root0 := Elkies28.K28Z010.datum295.root
  root1 := Elkies28.K28Z010.datum296.root
  root2 := Elkies28.K28Z010.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143254)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57712, by decide⟩ ⟨57713, by decide⟩ ⟨57714, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143254) = [(57712, 2), (57713, 2), (57714, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum295 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum296 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum297 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum295 (mem288 Elkies28.K28Z010.datum295 hm0) ⟨57712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum296 (mem288 Elkies28.K28Z010.datum296 hm1) ⟨57713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum297 (mem288 Elkies28.K28Z010.datum297 hm2) ⟨57714, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143254

namespace Row143255
local instance : Fact (Nat.Prime 718171) := ⟨Elkies28.K28Z010.datum299.prime⟩
noncomputable def split : SplitData 718171 where
  t0 := Elkies28.K28Z010.datum299.translatedRoot
  t1 := Elkies28.K28Z010.datum300.translatedRoot
  t2 := Elkies28.K28Z010.datum301.translatedRoot
  exponent := Elkies28.K28Z010.datum299.exponent
  root0 := Elkies28.K28Z010.datum299.root
  root1 := Elkies28.K28Z010.datum300.root
  root2 := Elkies28.K28Z010.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143255)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57716, by decide⟩ ⟨57717, by decide⟩ ⟨57718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143255) = [(57716, 2), (57717, 2), (57718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum299 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum300 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum301 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum299 (mem288 Elkies28.K28Z010.datum299 hm0) ⟨57716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum300 (mem288 Elkies28.K28Z010.datum300 hm1) ⟨57717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum301 (mem288 Elkies28.K28Z010.datum301 hm2) ⟨57718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143255

namespace Row143256
local instance : Fact (Nat.Prime 718271) := ⟨Elkies28.K28Z010.datum303.prime⟩
noncomputable def split : SplitData 718271 where
  t0 := Elkies28.K28Z010.datum303.translatedRoot
  t1 := Elkies28.K28Z010.datum304.translatedRoot
  t2 := Elkies28.K28Z010.datum305.translatedRoot
  exponent := Elkies28.K28Z010.datum303.exponent
  root0 := Elkies28.K28Z010.datum303.root
  root1 := Elkies28.K28Z010.datum304.root
  root2 := Elkies28.K28Z010.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143256)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57720, by decide⟩ ⟨57721, by decide⟩ ⟨57722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143256) = [(57720, 2), (57721, 2), (57722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum303 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum304 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum305 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum303 (mem288 Elkies28.K28Z010.datum303 hm0) ⟨57720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum304 (mem288 Elkies28.K28Z010.datum304 hm1) ⟨57721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum305 (mem288 Elkies28.K28Z010.datum305 hm2) ⟨57722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143256

namespace Row143257
local instance : Fact (Nat.Prime 718331) := ⟨Elkies28.K28Z010.datum308.prime⟩
noncomputable def split : SplitData 718331 where
  t0 := Elkies28.K28Z010.datum308.translatedRoot
  t1 := Elkies28.K28Z010.datum309.translatedRoot
  t2 := Elkies28.K28Z010.datum310.translatedRoot
  exponent := Elkies28.K28Z010.datum308.exponent
  root0 := Elkies28.K28Z010.datum308.root
  root1 := Elkies28.K28Z010.datum309.root
  root2 := Elkies28.K28Z010.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143257)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57725, by decide⟩ ⟨57726, by decide⟩ ⟨57727, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143257) = [(57725, 2), (57726, 2), (57727, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum308 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum309 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum310 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum308 (mem288 Elkies28.K28Z010.datum308 hm0) ⟨57725, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum309 (mem288 Elkies28.K28Z010.datum309 hm1) ⟨57726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum310 (mem288 Elkies28.K28Z010.datum310 hm2) ⟨57727, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143257

namespace Row143258
local instance : Fact (Nat.Prime 718337) := ⟨Elkies28.K28Z010.datum311.prime⟩
noncomputable def split : SplitData 718337 where
  t0 := Elkies28.K28Z010.datum311.translatedRoot
  t1 := Elkies28.K28Z010.datum312.translatedRoot
  t2 := Elkies28.K28Z010.datum313.translatedRoot
  exponent := Elkies28.K28Z010.datum311.exponent
  root0 := Elkies28.K28Z010.datum311.root
  root1 := Elkies28.K28Z010.datum312.root
  root2 := Elkies28.K28Z010.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143258)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57728, by decide⟩ ⟨57729, by decide⟩ ⟨57730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143258) = [(57728, 2), (57729, 2), (57730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum311 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum312 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum313 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum311 (mem288 Elkies28.K28Z010.datum311 hm0) ⟨57728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum312 (mem288 Elkies28.K28Z010.datum312 hm1) ⟨57729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum313 (mem288 Elkies28.K28Z010.datum313 hm2) ⟨57730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143258

namespace Row143259
local instance : Fact (Nat.Prime 718381) := ⟨Elkies28.K28Z010.datum315.prime⟩
noncomputable def split : SplitData 718381 where
  t0 := Elkies28.K28Z010.datum315.translatedRoot
  t1 := Elkies28.K28Z010.datum316.translatedRoot
  t2 := Elkies28.K28Z010.datum317.translatedRoot
  exponent := Elkies28.K28Z010.datum315.exponent
  root0 := Elkies28.K28Z010.datum315.root
  root1 := Elkies28.K28Z010.datum316.root
  root2 := Elkies28.K28Z010.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143259)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57732, by decide⟩ ⟨57733, by decide⟩ ⟨57734, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143259) = [(57732, 2), (57733, 2), (57734, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum315 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum316 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum317 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum315 (mem288 Elkies28.K28Z010.datum315 hm0) ⟨57732, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum316 (mem288 Elkies28.K28Z010.datum316 hm1) ⟨57733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum317 (mem288 Elkies28.K28Z010.datum317 hm2) ⟨57734, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143259

namespace Row143260
local instance : Fact (Nat.Prime 718457) := ⟨Elkies28.K28Z010.datum324.prime⟩
noncomputable def split : SplitData 718457 where
  t0 := Elkies28.K28Z010.datum324.translatedRoot
  t1 := Elkies28.K28Z010.datum325.translatedRoot
  t2 := Elkies28.K28Z010.datum326.translatedRoot
  exponent := Elkies28.K28Z010.datum324.exponent
  root0 := Elkies28.K28Z010.datum324.root
  root1 := Elkies28.K28Z010.datum325.root
  root2 := Elkies28.K28Z010.datum326.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143260)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57741, by decide⟩ ⟨57742, by decide⟩ ⟨57743, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143260) = [(57741, 2), (57742, 2), (57743, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum324 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum325 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum326 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum324 (mem288 Elkies28.K28Z010.datum324 hm0) ⟨57741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum325 (mem288 Elkies28.K28Z010.datum325 hm1) ⟨57742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum326 (mem288 Elkies28.K28Z010.datum326 hm2) ⟨57743, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143260

namespace Row143261
local instance : Fact (Nat.Prime 718723) := ⟨Elkies28.K28Z010.datum336.prime⟩
noncomputable def split : SplitData 718723 where
  t0 := Elkies28.K28Z010.datum336.translatedRoot
  t1 := Elkies28.K28Z010.datum337.translatedRoot
  t2 := Elkies28.K28Z010.datum338.translatedRoot
  exponent := Elkies28.K28Z010.datum336.exponent
  root0 := Elkies28.K28Z010.datum336.root
  root1 := Elkies28.K28Z010.datum337.root
  root2 := Elkies28.K28Z010.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143261)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57753, by decide⟩ ⟨57754, by decide⟩ ⟨57755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143261) = [(57753, 2), (57754, 2), (57755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum336 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum337 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum338 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum336 (mem288 Elkies28.K28Z010.datum336 hm0) ⟨57753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum337 (mem288 Elkies28.K28Z010.datum337 hm1) ⟨57754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum338 (mem288 Elkies28.K28Z010.datum338 hm2) ⟨57755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143261

namespace Row143262
local instance : Fact (Nat.Prime 718813) := ⟨Elkies28.K28Z010.datum342.prime⟩
noncomputable def split : SplitData 718813 where
  t0 := Elkies28.K28Z010.datum342.translatedRoot
  t1 := Elkies28.K28Z010.datum343.translatedRoot
  t2 := Elkies28.K28Z010.datum344.translatedRoot
  exponent := Elkies28.K28Z010.datum342.exponent
  root0 := Elkies28.K28Z010.datum342.root
  root1 := Elkies28.K28Z010.datum343.root
  root2 := Elkies28.K28Z010.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143262)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57759, by decide⟩ ⟨57760, by decide⟩ ⟨57761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143262) = [(57759, 2), (57760, 2), (57761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum342 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum343 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum344 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum342 (mem288 Elkies28.K28Z010.datum342 hm0) ⟨57759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum343 (mem288 Elkies28.K28Z010.datum343 hm1) ⟨57760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum344 (mem288 Elkies28.K28Z010.datum344 hm2) ⟨57761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143262

namespace Row143263
local instance : Fact (Nat.Prime 718931) := ⟨Elkies28.K28Z010.datum348.prime⟩
noncomputable def split : SplitData 718931 where
  t0 := Elkies28.K28Z010.datum348.translatedRoot
  t1 := Elkies28.K28Z010.datum349.translatedRoot
  t2 := Elkies28.K28Z010.datum350.translatedRoot
  exponent := Elkies28.K28Z010.datum348.exponent
  root0 := Elkies28.K28Z010.datum348.root
  root1 := Elkies28.K28Z010.datum349.root
  root2 := Elkies28.K28Z010.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143263)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57765, by decide⟩ ⟨57766, by decide⟩ ⟨57767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143263) = [(57765, 2), (57766, 2), (57767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum348 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum349 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum350 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum348 (mem288 Elkies28.K28Z010.datum348 hm0) ⟨57765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum349 (mem288 Elkies28.K28Z010.datum349 hm1) ⟨57766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum350 (mem288 Elkies28.K28Z010.datum350 hm2) ⟨57767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143263

namespace Row143264
local instance : Fact (Nat.Prime 719041) := ⟨Elkies28.K28Z010.datum354.prime⟩
noncomputable def split : SplitData 719041 where
  t0 := Elkies28.K28Z010.datum354.translatedRoot
  t1 := Elkies28.K28Z010.datum355.translatedRoot
  t2 := Elkies28.K28Z010.datum356.translatedRoot
  exponent := Elkies28.K28Z010.datum354.exponent
  root0 := Elkies28.K28Z010.datum354.root
  root1 := Elkies28.K28Z010.datum355.root
  root2 := Elkies28.K28Z010.datum356.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143264)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57771, by decide⟩ ⟨57772, by decide⟩ ⟨57773, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143264) = [(57771, 2), (57772, 2), (57773, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum354 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum355 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum356 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum354 (mem288 Elkies28.K28Z010.datum354 hm0) ⟨57771, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum355 (mem288 Elkies28.K28Z010.datum355 hm1) ⟨57772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum356 (mem288 Elkies28.K28Z010.datum356 hm2) ⟨57773, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143264

namespace Row143265
local instance : Fact (Nat.Prime 719063) := ⟨Elkies28.K28Z010.datum358.prime⟩
noncomputable def split : SplitData 719063 where
  t0 := Elkies28.K28Z010.datum358.translatedRoot
  t1 := Elkies28.K28Z010.datum359.translatedRoot
  t2 := Elkies28.K28Z010.datum360.translatedRoot
  exponent := Elkies28.K28Z010.datum358.exponent
  root0 := Elkies28.K28Z010.datum358.root
  root1 := Elkies28.K28Z010.datum359.root
  root2 := Elkies28.K28Z010.datum360.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143265)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57775, by decide⟩ ⟨57776, by decide⟩ ⟨57777, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143265) = [(57775, 2), (57776, 2), (57777, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum358 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum359 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum360 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum358 (mem288 Elkies28.K28Z010.datum358 hm0) ⟨57775, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum359 (mem288 Elkies28.K28Z010.datum359 hm1) ⟨57776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum360 (mem288 Elkies28.K28Z010.datum360 hm2) ⟨57777, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143265

namespace Row143266
local instance : Fact (Nat.Prime 719119) := ⟨Elkies28.K28Z010.datum362.prime⟩
noncomputable def split : SplitData 719119 where
  t0 := Elkies28.K28Z010.datum362.translatedRoot
  t1 := Elkies28.K28Z010.datum363.translatedRoot
  t2 := Elkies28.K28Z010.datum364.translatedRoot
  exponent := Elkies28.K28Z010.datum362.exponent
  root0 := Elkies28.K28Z010.datum362.root
  root1 := Elkies28.K28Z010.datum363.root
  root2 := Elkies28.K28Z010.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143266)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57779, by decide⟩ ⟨57780, by decide⟩ ⟨57781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143266) = [(57779, 2), (57780, 2), (57781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum362 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum363 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum364 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum362 (mem288 Elkies28.K28Z010.datum362 hm0) ⟨57779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum363 (mem288 Elkies28.K28Z010.datum363 hm1) ⟨57780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum364 (mem288 Elkies28.K28Z010.datum364 hm2) ⟨57781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143266

namespace Row143267
local instance : Fact (Nat.Prime 719149) := ⟨Elkies28.K28Z010.datum366.prime⟩
noncomputable def split : SplitData 719149 where
  t0 := Elkies28.K28Z010.datum366.translatedRoot
  t1 := Elkies28.K28Z010.datum367.translatedRoot
  t2 := Elkies28.K28Z010.datum368.translatedRoot
  exponent := Elkies28.K28Z010.datum366.exponent
  root0 := Elkies28.K28Z010.datum366.root
  root1 := Elkies28.K28Z010.datum367.root
  root2 := Elkies28.K28Z010.datum368.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143267)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57783, by decide⟩ ⟨57784, by decide⟩ ⟨57785, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143267) = [(57783, 2), (57784, 2), (57785, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum366 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum367 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum368 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum366 (mem288 Elkies28.K28Z010.datum366 hm0) ⟨57783, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum367 (mem288 Elkies28.K28Z010.datum367 hm1) ⟨57784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum368 (mem288 Elkies28.K28Z010.datum368 hm2) ⟨57785, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143267

namespace Row143268
local instance : Fact (Nat.Prime 719177) := ⟨Elkies28.K28Z010.datum370.prime⟩
noncomputable def split : SplitData 719177 where
  t0 := Elkies28.K28Z010.datum370.translatedRoot
  t1 := Elkies28.K28Z010.datum371.translatedRoot
  t2 := Elkies28.K28Z010.datum372.translatedRoot
  exponent := Elkies28.K28Z010.datum370.exponent
  root0 := Elkies28.K28Z010.datum370.root
  root1 := Elkies28.K28Z010.datum371.root
  root2 := Elkies28.K28Z010.datum372.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143268)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57787, by decide⟩ ⟨57788, by decide⟩ ⟨57789, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143268) = [(57787, 2), (57788, 2), (57789, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum370 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum371 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum372 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum370 (mem288 Elkies28.K28Z010.datum370 hm0) ⟨57787, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum371 (mem288 Elkies28.K28Z010.datum371 hm1) ⟨57788, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum372 (mem288 Elkies28.K28Z010.datum372 hm2) ⟨57789, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143268

namespace Row143269
local instance : Fact (Nat.Prime 719267) := ⟨Elkies28.K28Z010.datum376.prime⟩
noncomputable def split : SplitData 719267 where
  t0 := Elkies28.K28Z010.datum376.translatedRoot
  t1 := Elkies28.K28Z010.datum377.translatedRoot
  t2 := Elkies28.K28Z010.datum378.translatedRoot
  exponent := Elkies28.K28Z010.datum376.exponent
  root0 := Elkies28.K28Z010.datum376.root
  root1 := Elkies28.K28Z010.datum377.root
  root2 := Elkies28.K28Z010.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143269)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57793, by decide⟩ ⟨57794, by decide⟩ ⟨57795, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143269) = [(57793, 2), (57794, 2), (57795, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum376 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum377 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum378 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum376 (mem288 Elkies28.K28Z010.datum376 hm0) ⟨57793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum377 (mem288 Elkies28.K28Z010.datum377 hm1) ⟨57794, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum378 (mem288 Elkies28.K28Z010.datum378 hm2) ⟨57795, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143269

namespace Row143270
local instance : Fact (Nat.Prime 719447) := ⟨Elkies28.K28Z010.datum387.prime⟩
noncomputable def split : SplitData 719447 where
  t0 := Elkies28.K28Z010.datum387.translatedRoot
  t1 := Elkies28.K28Z010.datum388.translatedRoot
  t2 := Elkies28.K28Z010.datum389.translatedRoot
  exponent := Elkies28.K28Z010.datum387.exponent
  root0 := Elkies28.K28Z010.datum387.root
  root1 := Elkies28.K28Z010.datum388.root
  root2 := Elkies28.K28Z010.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143270)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57804, by decide⟩ ⟨57805, by decide⟩ ⟨57806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143270) = [(57804, 2), (57805, 2), (57806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum387 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum388 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum389 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum387 (mem289 Elkies28.K28Z010.datum387 hm0) ⟨57804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum388 (mem289 Elkies28.K28Z010.datum388 hm1) ⟨57805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum389 (mem289 Elkies28.K28Z010.datum389 hm2) ⟨57806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143270

namespace Row143271
local instance : Fact (Nat.Prime 719533) := ⟨Elkies28.K28Z010.datum391.prime⟩
noncomputable def split : SplitData 719533 where
  t0 := Elkies28.K28Z010.datum391.translatedRoot
  t1 := Elkies28.K28Z010.datum392.translatedRoot
  t2 := Elkies28.K28Z010.datum393.translatedRoot
  exponent := Elkies28.K28Z010.datum391.exponent
  root0 := Elkies28.K28Z010.datum391.root
  root1 := Elkies28.K28Z010.datum392.root
  root2 := Elkies28.K28Z010.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143271)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57808, by decide⟩ ⟨57809, by decide⟩ ⟨57810, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143271) = [(57808, 2), (57809, 2), (57810, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum391 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum392 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum393 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum391 (mem289 Elkies28.K28Z010.datum391 hm0) ⟨57808, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum392 (mem289 Elkies28.K28Z010.datum392 hm1) ⟨57809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum393 (mem289 Elkies28.K28Z010.datum393 hm2) ⟨57810, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143271

namespace Row143272
local instance : Fact (Nat.Prime 719573) := ⟨Elkies28.K28Z010.datum395.prime⟩
noncomputable def split : SplitData 719573 where
  t0 := Elkies28.K28Z010.datum395.translatedRoot
  t1 := Elkies28.K28Z010.datum396.translatedRoot
  t2 := Elkies28.K28Z010.datum397.translatedRoot
  exponent := Elkies28.K28Z010.datum395.exponent
  root0 := Elkies28.K28Z010.datum395.root
  root1 := Elkies28.K28Z010.datum396.root
  root2 := Elkies28.K28Z010.datum397.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143272)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57812, by decide⟩ ⟨57813, by decide⟩ ⟨57814, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143272) = [(57812, 2), (57813, 2), (57814, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum395 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum396 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum397 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum395 (mem289 Elkies28.K28Z010.datum395 hm0) ⟨57812, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum396 (mem289 Elkies28.K28Z010.datum396 hm1) ⟨57813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum397 (mem289 Elkies28.K28Z010.datum397 hm2) ⟨57814, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143272

namespace Row143273
local instance : Fact (Nat.Prime 719681) := ⟨Elkies28.K28Z010.datum400.prime⟩
noncomputable def split : SplitData 719681 where
  t0 := Elkies28.K28Z010.datum400.translatedRoot
  t1 := Elkies28.K28Z010.datum401.translatedRoot
  t2 := Elkies28.K28Z010.datum402.translatedRoot
  exponent := Elkies28.K28Z010.datum400.exponent
  root0 := Elkies28.K28Z010.datum400.root
  root1 := Elkies28.K28Z010.datum401.root
  root2 := Elkies28.K28Z010.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143273)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57817, by decide⟩ ⟨57818, by decide⟩ ⟨57819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143273) = [(57817, 2), (57818, 2), (57819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum400 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum401 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum402 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum400 (mem289 Elkies28.K28Z010.datum400 hm0) ⟨57817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum401 (mem289 Elkies28.K28Z010.datum401 hm1) ⟨57818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum402 (mem289 Elkies28.K28Z010.datum402 hm2) ⟨57819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143273

namespace Row143274
local instance : Fact (Nat.Prime 719683) := ⟨Elkies28.K28Z010.datum403.prime⟩
noncomputable def split : SplitData 719683 where
  t0 := Elkies28.K28Z010.datum403.translatedRoot
  t1 := Elkies28.K28Z010.datum404.translatedRoot
  t2 := Elkies28.K28Z010.datum405.translatedRoot
  exponent := Elkies28.K28Z010.datum403.exponent
  root0 := Elkies28.K28Z010.datum403.root
  root1 := Elkies28.K28Z010.datum404.root
  root2 := Elkies28.K28Z010.datum405.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143274)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57820, by decide⟩ ⟨57821, by decide⟩ ⟨57822, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143274) = [(57820, 2), (57821, 2), (57822, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum403 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum404 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum405 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum403 (mem289 Elkies28.K28Z010.datum403 hm0) ⟨57820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum404 (mem289 Elkies28.K28Z010.datum404 hm1) ⟨57821, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum405 (mem289 Elkies28.K28Z010.datum405 hm2) ⟨57822, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143274

namespace Row143275
local instance : Fact (Nat.Prime 719717) := ⟨Elkies28.K28Z010.datum408.prime⟩
noncomputable def split : SplitData 719717 where
  t0 := Elkies28.K28Z010.datum408.translatedRoot
  t1 := Elkies28.K28Z010.datum409.translatedRoot
  t2 := Elkies28.K28Z010.datum410.translatedRoot
  exponent := Elkies28.K28Z010.datum408.exponent
  root0 := Elkies28.K28Z010.datum408.root
  root1 := Elkies28.K28Z010.datum409.root
  root2 := Elkies28.K28Z010.datum410.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143275)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57825, by decide⟩ ⟨57826, by decide⟩ ⟨57827, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143275) = [(57825, 2), (57826, 2), (57827, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum408 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum409 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum410 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum408 (mem289 Elkies28.K28Z010.datum408 hm0) ⟨57825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum409 (mem289 Elkies28.K28Z010.datum409 hm1) ⟨57826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum410 (mem289 Elkies28.K28Z010.datum410 hm2) ⟨57827, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143275

namespace Row143276
local instance : Fact (Nat.Prime 719723) := ⟨Elkies28.K28Z010.datum411.prime⟩
noncomputable def split : SplitData 719723 where
  t0 := Elkies28.K28Z010.datum411.translatedRoot
  t1 := Elkies28.K28Z010.datum412.translatedRoot
  t2 := Elkies28.K28Z010.datum413.translatedRoot
  exponent := Elkies28.K28Z010.datum411.exponent
  root0 := Elkies28.K28Z010.datum411.root
  root1 := Elkies28.K28Z010.datum412.root
  root2 := Elkies28.K28Z010.datum413.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143276)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57828, by decide⟩ ⟨57829, by decide⟩ ⟨57830, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143276) = [(57828, 2), (57829, 2), (57830, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum411 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum412 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum413 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum411 (mem289 Elkies28.K28Z010.datum411 hm0) ⟨57828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum412 (mem289 Elkies28.K28Z010.datum412 hm1) ⟨57829, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum413 (mem289 Elkies28.K28Z010.datum413 hm2) ⟨57830, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143276

namespace Row143277
local instance : Fact (Nat.Prime 719903) := ⟨Elkies28.K28Z010.datum420.prime⟩
noncomputable def split : SplitData 719903 where
  t0 := Elkies28.K28Z010.datum420.translatedRoot
  t1 := Elkies28.K28Z010.datum421.translatedRoot
  t2 := Elkies28.K28Z010.datum422.translatedRoot
  exponent := Elkies28.K28Z010.datum420.exponent
  root0 := Elkies28.K28Z010.datum420.root
  root1 := Elkies28.K28Z010.datum421.root
  root2 := Elkies28.K28Z010.datum422.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143277)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57837, by decide⟩ ⟨57838, by decide⟩ ⟨57839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143277) = [(57837, 2), (57838, 2), (57839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum420 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum421 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum422 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum420 (mem289 Elkies28.K28Z010.datum420 hm0) ⟨57837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum421 (mem289 Elkies28.K28Z010.datum421 hm1) ⟨57838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum422 (mem289 Elkies28.K28Z010.datum422 hm2) ⟨57839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143277

namespace Row143278
local instance : Fact (Nat.Prime 719947) := ⟨Elkies28.K28Z010.datum424.prime⟩
noncomputable def split : SplitData 719947 where
  t0 := Elkies28.K28Z010.datum424.translatedRoot
  t1 := Elkies28.K28Z010.datum425.translatedRoot
  t2 := Elkies28.K28Z010.datum426.translatedRoot
  exponent := Elkies28.K28Z010.datum424.exponent
  root0 := Elkies28.K28Z010.datum424.root
  root1 := Elkies28.K28Z010.datum425.root
  root2 := Elkies28.K28Z010.datum426.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143278)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57841, by decide⟩ ⟨57842, by decide⟩ ⟨57843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143278) = [(57841, 2), (57842, 2), (57843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum424 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum425 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum426 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum424 (mem289 Elkies28.K28Z010.datum424 hm0) ⟨57841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum425 (mem289 Elkies28.K28Z010.datum425 hm1) ⟨57842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum426 (mem289 Elkies28.K28Z010.datum426 hm2) ⟨57843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143278

namespace Row143279
local instance : Fact (Nat.Prime 719981) := ⟨Elkies28.K28Z010.datum429.prime⟩
noncomputable def split : SplitData 719981 where
  t0 := Elkies28.K28Z010.datum429.translatedRoot
  t1 := Elkies28.K28Z010.datum430.translatedRoot
  t2 := Elkies28.K28Z010.datum431.translatedRoot
  exponent := Elkies28.K28Z010.datum429.exponent
  root0 := Elkies28.K28Z010.datum429.root
  root1 := Elkies28.K28Z010.datum430.root
  root2 := Elkies28.K28Z010.datum431.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143279)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57846, by decide⟩ ⟨57847, by decide⟩ ⟨57848, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143279) = [(57846, 2), (57847, 2), (57848, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum429 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum430 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum431 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum429 (mem289 Elkies28.K28Z010.datum429 hm0) ⟨57846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum430 (mem289 Elkies28.K28Z010.datum430 hm1) ⟨57847, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum431 (mem289 Elkies28.K28Z010.datum431 hm2) ⟨57848, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143279

namespace Row143280
local instance : Fact (Nat.Prime 720007) := ⟨Elkies28.K28Z010.datum432.prime⟩
noncomputable def split : SplitData 720007 where
  t0 := Elkies28.K28Z010.datum432.translatedRoot
  t1 := Elkies28.K28Z010.datum433.translatedRoot
  t2 := Elkies28.K28Z010.datum434.translatedRoot
  exponent := Elkies28.K28Z010.datum432.exponent
  root0 := Elkies28.K28Z010.datum432.root
  root1 := Elkies28.K28Z010.datum433.root
  root2 := Elkies28.K28Z010.datum434.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143280)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57849, by decide⟩ ⟨57850, by decide⟩ ⟨57851, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143280) = [(57849, 2), (57850, 2), (57851, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum432 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum433 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum434 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum432 (mem289 Elkies28.K28Z010.datum432 hm0) ⟨57849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum433 (mem289 Elkies28.K28Z010.datum433 hm1) ⟨57850, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum434 (mem289 Elkies28.K28Z010.datum434 hm2) ⟨57851, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143280

namespace Row143281
local instance : Fact (Nat.Prime 720053) := ⟨Elkies28.K28Z010.datum437.prime⟩
noncomputable def split : SplitData 720053 where
  t0 := Elkies28.K28Z010.datum437.translatedRoot
  t1 := Elkies28.K28Z010.datum438.translatedRoot
  t2 := Elkies28.K28Z010.datum439.translatedRoot
  exponent := Elkies28.K28Z010.datum437.exponent
  root0 := Elkies28.K28Z010.datum437.root
  root1 := Elkies28.K28Z010.datum438.root
  root2 := Elkies28.K28Z010.datum439.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143281)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57854, by decide⟩ ⟨57855, by decide⟩ ⟨57856, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143281) = [(57854, 2), (57855, 2), (57856, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum437 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum438 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum439 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum437 (mem289 Elkies28.K28Z010.datum437 hm0) ⟨57854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum438 (mem289 Elkies28.K28Z010.datum438 hm1) ⟨57855, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum439 (mem289 Elkies28.K28Z010.datum439 hm2) ⟨57856, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143281

namespace Row143282
local instance : Fact (Nat.Prime 720229) := ⟨Elkies28.K28Z010.datum449.prime⟩
noncomputable def split : SplitData 720229 where
  t0 := Elkies28.K28Z010.datum449.translatedRoot
  t1 := Elkies28.K28Z010.datum450.translatedRoot
  t2 := Elkies28.K28Z010.datum451.translatedRoot
  exponent := Elkies28.K28Z010.datum449.exponent
  root0 := Elkies28.K28Z010.datum449.root
  root1 := Elkies28.K28Z010.datum450.root
  root2 := Elkies28.K28Z010.datum451.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143282)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57866, by decide⟩ ⟨57867, by decide⟩ ⟨57868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143282) = [(57866, 2), (57867, 2), (57868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum449 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum450 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum451 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum449 (mem289 Elkies28.K28Z010.datum449 hm0) ⟨57866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum450 (mem289 Elkies28.K28Z010.datum450 hm1) ⟨57867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum451 (mem289 Elkies28.K28Z010.datum451 hm2) ⟨57868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143282

namespace Row143283
local instance : Fact (Nat.Prime 720299) := ⟨Elkies28.K28Z010.datum456.prime⟩
noncomputable def split : SplitData 720299 where
  t0 := Elkies28.K28Z010.datum456.translatedRoot
  t1 := Elkies28.K28Z010.datum457.translatedRoot
  t2 := Elkies28.K28Z010.datum458.translatedRoot
  exponent := Elkies28.K28Z010.datum456.exponent
  root0 := Elkies28.K28Z010.datum456.root
  root1 := Elkies28.K28Z010.datum457.root
  root2 := Elkies28.K28Z010.datum458.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143283)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57873, by decide⟩ ⟨57874, by decide⟩ ⟨57875, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143283) = [(57873, 2), (57874, 2), (57875, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum456 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum457 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum458 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum456 (mem289 Elkies28.K28Z010.datum456 hm0) ⟨57873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum457 (mem289 Elkies28.K28Z010.datum457 hm1) ⟨57874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum458 (mem289 Elkies28.K28Z010.datum458 hm2) ⟨57875, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143283

namespace Row143284
local instance : Fact (Nat.Prime 720397) := ⟨Elkies28.K28Z010.datum462.prime⟩
noncomputable def split : SplitData 720397 where
  t0 := Elkies28.K28Z010.datum462.translatedRoot
  t1 := Elkies28.K28Z010.datum463.translatedRoot
  t2 := Elkies28.K28Z010.datum464.translatedRoot
  exponent := Elkies28.K28Z010.datum462.exponent
  root0 := Elkies28.K28Z010.datum462.root
  root1 := Elkies28.K28Z010.datum463.root
  root2 := Elkies28.K28Z010.datum464.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143284)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57879, by decide⟩ ⟨57880, by decide⟩ ⟨57881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143284) = [(57879, 2), (57880, 2), (57881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum462 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum463 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum464 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum462 (mem289 Elkies28.K28Z010.datum462 hm0) ⟨57879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum463 (mem289 Elkies28.K28Z010.datum463 hm1) ⟨57880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum464 (mem289 Elkies28.K28Z010.datum464 hm2) ⟨57881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143284

namespace Row143285
local instance : Fact (Nat.Prime 720413) := ⟨Elkies28.K28Z010.datum467.prime⟩
noncomputable def split : SplitData 720413 where
  t0 := Elkies28.K28Z010.datum467.translatedRoot
  t1 := Elkies28.K28Z010.datum468.translatedRoot
  t2 := Elkies28.K28Z010.datum469.translatedRoot
  exponent := Elkies28.K28Z010.datum467.exponent
  root0 := Elkies28.K28Z010.datum467.root
  root1 := Elkies28.K28Z010.datum468.root
  root2 := Elkies28.K28Z010.datum469.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143285)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57884, by decide⟩ ⟨57885, by decide⟩ ⟨57886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143285) = [(57884, 2), (57885, 2), (57886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum467 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum468 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum469 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum467 (mem289 Elkies28.K28Z010.datum467 hm0) ⟨57884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum468 (mem289 Elkies28.K28Z010.datum468 hm1) ⟨57885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum469 (mem289 Elkies28.K28Z010.datum469 hm2) ⟨57886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143285

namespace Row143286
local instance : Fact (Nat.Prime 720439) := ⟨Elkies28.K28Z010.datum470.prime⟩
noncomputable def split : SplitData 720439 where
  t0 := Elkies28.K28Z010.datum470.translatedRoot
  t1 := Elkies28.K28Z010.datum471.translatedRoot
  t2 := Elkies28.K28Z010.datum472.translatedRoot
  exponent := Elkies28.K28Z010.datum470.exponent
  root0 := Elkies28.K28Z010.datum470.root
  root1 := Elkies28.K28Z010.datum471.root
  root2 := Elkies28.K28Z010.datum472.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143286)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57887, by decide⟩ ⟨57888, by decide⟩ ⟨57889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143286) = [(57887, 2), (57888, 2), (57889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum470 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum471 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum472 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum470 (mem289 Elkies28.K28Z010.datum470 hm0) ⟨57887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum471 (mem289 Elkies28.K28Z010.datum471 hm1) ⟨57888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum472 (mem289 Elkies28.K28Z010.datum472 hm2) ⟨57889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143286

namespace Row143287
local instance : Fact (Nat.Prime 720481) := ⟨Elkies28.K28Z010.datum473.prime⟩
noncomputable def split : SplitData 720481 where
  t0 := Elkies28.K28Z010.datum473.translatedRoot
  t1 := Elkies28.K28Z010.datum474.translatedRoot
  t2 := Elkies28.K28Z010.datum475.translatedRoot
  exponent := Elkies28.K28Z010.datum473.exponent
  root0 := Elkies28.K28Z010.datum473.root
  root1 := Elkies28.K28Z010.datum474.root
  root2 := Elkies28.K28Z010.datum475.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143287)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57890, by decide⟩ ⟨57891, by decide⟩ ⟨57892, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143287) = [(57890, 2), (57891, 2), (57892, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum473 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum474 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum475 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum473 (mem289 Elkies28.K28Z010.datum473 hm0) ⟨57890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum474 (mem289 Elkies28.K28Z010.datum474 hm1) ⟨57891, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum475 (mem289 Elkies28.K28Z010.datum475 hm2) ⟨57892, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143287

namespace Row143288
local instance : Fact (Nat.Prime 720497) := ⟨Elkies28.K28Z010.datum477.prime⟩
noncomputable def split : SplitData 720497 where
  t0 := Elkies28.K28Z010.datum477.translatedRoot
  t1 := Elkies28.K28Z010.datum478.translatedRoot
  t2 := Elkies28.K28Z010.datum479.translatedRoot
  exponent := Elkies28.K28Z010.datum477.exponent
  root0 := Elkies28.K28Z010.datum477.root
  root1 := Elkies28.K28Z010.datum478.root
  root2 := Elkies28.K28Z010.datum479.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143288)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57894, by decide⟩ ⟨57895, by decide⟩ ⟨57896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143288) = [(57894, 2), (57895, 2), (57896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum477 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum478 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum479 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum477 (mem289 Elkies28.K28Z010.datum477 hm0) ⟨57894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum478 (mem289 Elkies28.K28Z010.datum478 hm1) ⟨57895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum479 (mem289 Elkies28.K28Z010.datum479 hm2) ⟨57896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143288

namespace Row143289
local instance : Fact (Nat.Prime 720619) := ⟨Elkies28.K28Z010.datum485.prime⟩
noncomputable def split : SplitData 720619 where
  t0 := Elkies28.K28Z010.datum485.translatedRoot
  t1 := Elkies28.K28Z010.datum486.translatedRoot
  t2 := Elkies28.K28Z010.datum487.translatedRoot
  exponent := Elkies28.K28Z010.datum485.exponent
  root0 := Elkies28.K28Z010.datum485.root
  root1 := Elkies28.K28Z010.datum486.root
  root2 := Elkies28.K28Z010.datum487.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143289)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57902, by decide⟩ ⟨57903, by decide⟩ ⟨57904, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143289) = [(57902, 2), (57903, 2), (57904, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum485 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum486 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum487 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum485 (mem289 Elkies28.K28Z010.datum485 hm0) ⟨57902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum486 (mem289 Elkies28.K28Z010.datum486 hm1) ⟨57903, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum487 (mem289 Elkies28.K28Z010.datum487 hm2) ⟨57904, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143289

namespace Row143290
local instance : Fact (Nat.Prime 720703) := ⟨Elkies28.K28Z010.datum492.prime⟩
noncomputable def split : SplitData 720703 where
  t0 := Elkies28.K28Z010.datum492.translatedRoot
  t1 := Elkies28.K28Z010.datum493.translatedRoot
  t2 := Elkies28.K28Z010.datum494.translatedRoot
  exponent := Elkies28.K28Z010.datum492.exponent
  root0 := Elkies28.K28Z010.datum492.root
  root1 := Elkies28.K28Z010.datum493.root
  root2 := Elkies28.K28Z010.datum494.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143290)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57909, by decide⟩ ⟨57910, by decide⟩ ⟨57911, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143290) = [(57909, 2), (57910, 2), (57911, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum492 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum493 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum494 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum492 (mem289 Elkies28.K28Z010.datum492 hm0) ⟨57909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum493 (mem289 Elkies28.K28Z010.datum493 hm1) ⟨57910, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum494 (mem289 Elkies28.K28Z010.datum494 hm2) ⟨57911, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143290

namespace Row143291
local instance : Fact (Nat.Prime 720763) := ⟨Elkies28.K28Z010.datum495.prime⟩
noncomputable def split : SplitData 720763 where
  t0 := Elkies28.K28Z010.datum495.translatedRoot
  t1 := Elkies28.K28Z010.datum496.translatedRoot
  t2 := Elkies28.K28Z010.datum497.translatedRoot
  exponent := Elkies28.K28Z010.datum495.exponent
  root0 := Elkies28.K28Z010.datum495.root
  root1 := Elkies28.K28Z010.datum496.root
  root2 := Elkies28.K28Z010.datum497.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143291)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57912, by decide⟩ ⟨57913, by decide⟩ ⟨57914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143291) = [(57912, 2), (57913, 2), (57914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum495 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum496 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum497 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum495 (mem289 Elkies28.K28Z010.datum495 hm0) ⟨57912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum496 (mem289 Elkies28.K28Z010.datum496 hm1) ⟨57913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum497 (mem289 Elkies28.K28Z010.datum497 hm2) ⟨57914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143291

namespace Row143292
local instance : Fact (Nat.Prime 720767) := ⟨Elkies28.K28Z010.datum498.prime⟩
noncomputable def split : SplitData 720767 where
  t0 := Elkies28.K28Z010.datum498.translatedRoot
  t1 := Elkies28.K28Z010.datum499.translatedRoot
  t2 := Elkies28.K28Z010.datum500.translatedRoot
  exponent := Elkies28.K28Z010.datum498.exponent
  root0 := Elkies28.K28Z010.datum498.root
  root1 := Elkies28.K28Z010.datum499.root
  root2 := Elkies28.K28Z010.datum500.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143292)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57915, by decide⟩ ⟨57916, by decide⟩ ⟨57917, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143292) = [(57915, 2), (57916, 2), (57917, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum498 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum499 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum500 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum498 (mem289 Elkies28.K28Z010.datum498 hm0) ⟨57915, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum499 (mem289 Elkies28.K28Z010.datum499 hm1) ⟨57916, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum500 (mem289 Elkies28.K28Z010.datum500 hm2) ⟨57917, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143292

namespace Row143293
local instance : Fact (Nat.Prime 720971) := ⟨Elkies28.K28Z010.datum510.prime⟩
noncomputable def split : SplitData 720971 where
  t0 := Elkies28.K28Z010.datum510.translatedRoot
  t1 := Elkies28.K28Z010.datum511.translatedRoot
  t2 := Elkies28.K28Z010.datum512.translatedRoot
  exponent := Elkies28.K28Z010.datum510.exponent
  root0 := Elkies28.K28Z010.datum510.root
  root1 := Elkies28.K28Z010.datum511.root
  root2 := Elkies28.K28Z010.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143293)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57927, by decide⟩ ⟨57928, by decide⟩ ⟨57929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143293) = [(57927, 2), (57928, 2), (57929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum510 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum511 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum512 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum510 (mem289 Elkies28.K28Z010.datum510 hm0) ⟨57927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum511 (mem289 Elkies28.K28Z010.datum511 hm1) ⟨57928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum512 (mem289 Elkies28.K28Z010.datum512 hm2) ⟨57929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143293

namespace Row143294
local instance : Fact (Nat.Prime 720983) := ⟨Elkies28.K28Z010.datum513.prime⟩
noncomputable def split : SplitData 720983 where
  t0 := Elkies28.K28Z010.datum513.translatedRoot
  t1 := Elkies28.K28Z010.datum514.translatedRoot
  t2 := Elkies28.K28Z010.datum515.translatedRoot
  exponent := Elkies28.K28Z010.datum513.exponent
  root0 := Elkies28.K28Z010.datum513.root
  root1 := Elkies28.K28Z010.datum514.root
  root2 := Elkies28.K28Z010.datum515.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143294)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57930, by decide⟩ ⟨57931, by decide⟩ ⟨57932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143294) = [(57930, 2), (57931, 2), (57932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum513 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum514 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum515 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum513 (mem289 Elkies28.K28Z010.datum513 hm0) ⟨57930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum514 (mem289 Elkies28.K28Z010.datum514 hm1) ⟨57931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum515 (mem289 Elkies28.K28Z010.datum515 hm2) ⟨57932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143294

namespace Row143295
local instance : Fact (Nat.Prime 720991) := ⟨Elkies28.K28Z010.datum516.prime⟩
noncomputable def split : SplitData 720991 where
  t0 := Elkies28.K28Z010.datum516.translatedRoot
  t1 := Elkies28.K28Z010.datum517.translatedRoot
  t2 := Elkies28.K28Z010.datum518.translatedRoot
  exponent := Elkies28.K28Z010.datum516.exponent
  root0 := Elkies28.K28Z010.datum516.root
  root1 := Elkies28.K28Z010.datum517.root
  root2 := Elkies28.K28Z010.datum518.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143295)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57933, by decide⟩ ⟨57934, by decide⟩ ⟨57935, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143295) = [(57933, 2), (57934, 2), (57935, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum516 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum517 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum518 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum516 (mem289 Elkies28.K28Z010.datum516 hm0) ⟨57933, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum517 (mem289 Elkies28.K28Z010.datum517 hm1) ⟨57934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum518 (mem289 Elkies28.K28Z010.datum518 hm2) ⟨57935, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143295

namespace Row143296
local instance : Fact (Nat.Prime 721199) := ⟨Elkies28.K28Z010.datum531.prime⟩
noncomputable def split : SplitData 721199 where
  t0 := Elkies28.K28Z010.datum531.translatedRoot
  t1 := Elkies28.K28Z010.datum532.translatedRoot
  t2 := Elkies28.K28Z010.datum533.translatedRoot
  exponent := Elkies28.K28Z010.datum531.exponent
  root0 := Elkies28.K28Z010.datum531.root
  root1 := Elkies28.K28Z010.datum532.root
  root2 := Elkies28.K28Z010.datum533.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143296)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57948, by decide⟩ ⟨57949, by decide⟩ ⟨57950, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143296) = [(57948, 2), (57949, 2), (57950, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum531 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum532 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum533 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum531 (mem289 Elkies28.K28Z010.datum531 hm0) ⟨57948, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum532 (mem289 Elkies28.K28Z010.datum532 hm1) ⟨57949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum533 (mem289 Elkies28.K28Z010.datum533 hm2) ⟨57950, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143296

namespace Row143297
local instance : Fact (Nat.Prime 721213) := ⟨Elkies28.K28Z010.datum535.prime⟩
noncomputable def split : SplitData 721213 where
  t0 := Elkies28.K28Z010.datum535.translatedRoot
  t1 := Elkies28.K28Z010.datum536.translatedRoot
  t2 := Elkies28.K28Z010.datum537.translatedRoot
  exponent := Elkies28.K28Z010.datum535.exponent
  root0 := Elkies28.K28Z010.datum535.root
  root1 := Elkies28.K28Z010.datum536.root
  root2 := Elkies28.K28Z010.datum537.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143297)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57952, by decide⟩ ⟨57953, by decide⟩ ⟨57954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143297) = [(57952, 2), (57953, 2), (57954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum535 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum536 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum537 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum535 (mem289 Elkies28.K28Z010.datum535 hm0) ⟨57952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum536 (mem289 Elkies28.K28Z010.datum536 hm1) ⟨57953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum537 (mem289 Elkies28.K28Z010.datum537 hm2) ⟨57954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143297

namespace Row143298
local instance : Fact (Nat.Prime 721397) := ⟨Elkies28.K28Z010.datum547.prime⟩
noncomputable def split : SplitData 721397 where
  t0 := Elkies28.K28Z010.datum547.translatedRoot
  t1 := Elkies28.K28Z010.datum548.translatedRoot
  t2 := Elkies28.K28Z010.datum549.translatedRoot
  exponent := Elkies28.K28Z010.datum547.exponent
  root0 := Elkies28.K28Z010.datum547.root
  root1 := Elkies28.K28Z010.datum548.root
  root2 := Elkies28.K28Z010.datum549.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143298)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57964, by decide⟩ ⟨57965, by decide⟩ ⟨57966, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143298) = [(57964, 2), (57965, 2), (57966, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum547 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum548 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum549 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum547 (mem289 Elkies28.K28Z010.datum547 hm0) ⟨57964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum548 (mem289 Elkies28.K28Z010.datum548 hm1) ⟨57965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum549 (mem289 Elkies28.K28Z010.datum549 hm2) ⟨57966, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143298

namespace Row143299
local instance : Fact (Nat.Prime 721499) := ⟨Elkies28.K28Z010.datum552.prime⟩
noncomputable def split : SplitData 721499 where
  t0 := Elkies28.K28Z010.datum552.translatedRoot
  t1 := Elkies28.K28Z010.datum553.translatedRoot
  t2 := Elkies28.K28Z010.datum554.translatedRoot
  exponent := Elkies28.K28Z010.datum552.exponent
  root0 := Elkies28.K28Z010.datum552.root
  root1 := Elkies28.K28Z010.datum553.root
  root2 := Elkies28.K28Z010.datum554.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143299)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57969, by decide⟩ ⟨57970, by decide⟩ ⟨57971, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143299) = [(57969, 2), (57970, 2), (57971, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum552 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum553 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum554 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum552 (mem289 Elkies28.K28Z010.datum552 hm0) ⟨57969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum553 (mem289 Elkies28.K28Z010.datum553 hm1) ⟨57970, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum554 (mem289 Elkies28.K28Z010.datum554 hm2) ⟨57971, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143299

namespace Row143300
local instance : Fact (Nat.Prime 721571) := ⟨Elkies28.K28Z010.datum555.prime⟩
noncomputable def split : SplitData 721571 where
  t0 := Elkies28.K28Z010.datum555.translatedRoot
  t1 := Elkies28.K28Z010.datum556.translatedRoot
  t2 := Elkies28.K28Z010.datum557.translatedRoot
  exponent := Elkies28.K28Z010.datum555.exponent
  root0 := Elkies28.K28Z010.datum555.root
  root1 := Elkies28.K28Z010.datum556.root
  root2 := Elkies28.K28Z010.datum557.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143300)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57972, by decide⟩ ⟨57973, by decide⟩ ⟨57974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143300) = [(57972, 2), (57973, 2), (57974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum555 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum556 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum557 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum555 (mem289 Elkies28.K28Z010.datum555 hm0) ⟨57972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum556 (mem289 Elkies28.K28Z010.datum556 hm1) ⟨57973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum557 (mem289 Elkies28.K28Z010.datum557 hm2) ⟨57974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143300

namespace Row143301
local instance : Fact (Nat.Prime 721613) := ⟨Elkies28.K28Z010.datum560.prime⟩
noncomputable def split : SplitData 721613 where
  t0 := Elkies28.K28Z010.datum560.translatedRoot
  t1 := Elkies28.K28Z010.datum561.translatedRoot
  t2 := Elkies28.K28Z010.datum562.translatedRoot
  exponent := Elkies28.K28Z010.datum560.exponent
  root0 := Elkies28.K28Z010.datum560.root
  root1 := Elkies28.K28Z010.datum561.root
  root2 := Elkies28.K28Z010.datum562.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143301)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57977, by decide⟩ ⟨57978, by decide⟩ ⟨57979, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143301) = [(57977, 2), (57978, 2), (57979, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum560 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum561 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum562 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum560 (mem289 Elkies28.K28Z010.datum560 hm0) ⟨57977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum561 (mem289 Elkies28.K28Z010.datum561 hm1) ⟨57978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum562 (mem289 Elkies28.K28Z010.datum562 hm2) ⟨57979, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143301

namespace Row143302
local instance : Fact (Nat.Prime 721687) := ⟨Elkies28.K28Z010.datum565.prime⟩
noncomputable def split : SplitData 721687 where
  t0 := Elkies28.K28Z010.datum565.translatedRoot
  t1 := Elkies28.K28Z010.datum566.translatedRoot
  t2 := Elkies28.K28Z010.datum567.translatedRoot
  exponent := Elkies28.K28Z010.datum565.exponent
  root0 := Elkies28.K28Z010.datum565.root
  root1 := Elkies28.K28Z010.datum566.root
  root2 := Elkies28.K28Z010.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143302)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57982, by decide⟩ ⟨57983, by decide⟩ ⟨57984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143302) = [(57982, 2), (57983, 2), (57984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum565 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum566 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum567 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum565 (mem289 Elkies28.K28Z010.datum565 hm0) ⟨57982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum566 (mem289 Elkies28.K28Z010.datum566 hm1) ⟨57983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum567 (mem289 Elkies28.K28Z010.datum567 hm2) ⟨57984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143302

namespace Row143303
local instance : Fact (Nat.Prime 721843) := ⟨Elkies28.K28Z010.datum571.prime⟩
noncomputable def split : SplitData 721843 where
  t0 := Elkies28.K28Z010.datum571.translatedRoot
  t1 := Elkies28.K28Z010.datum572.translatedRoot
  t2 := Elkies28.K28Z010.datum573.translatedRoot
  exponent := Elkies28.K28Z010.datum571.exponent
  root0 := Elkies28.K28Z010.datum571.root
  root1 := Elkies28.K28Z010.datum572.root
  root2 := Elkies28.K28Z010.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143303)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57988, by decide⟩ ⟨57989, by decide⟩ ⟨57990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143303) = [(57988, 2), (57989, 2), (57990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum571 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum572 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum573 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum571 (mem289 Elkies28.K28Z010.datum571 hm0) ⟨57988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum572 (mem289 Elkies28.K28Z010.datum572 hm1) ⟨57989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum573 (mem289 Elkies28.K28Z010.datum573 hm2) ⟨57990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143303

namespace Row143304
local instance : Fact (Nat.Prime 721909) := ⟨Elkies28.K28Z010.datum575.prime⟩
noncomputable def split : SplitData 721909 where
  t0 := Elkies28.K28Z010.datum575.translatedRoot
  t1 := Elkies28.K28Z010.datum576.translatedRoot
  t2 := Elkies28.K28Z010.datum577.translatedRoot
  exponent := Elkies28.K28Z010.datum575.exponent
  root0 := Elkies28.K28Z010.datum575.root
  root1 := Elkies28.K28Z010.datum576.root
  root2 := Elkies28.K28Z010.datum577.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143304)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57992, by decide⟩ ⟨57993, by decide⟩ ⟨57994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143304) = [(57992, 2), (57993, 2), (57994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum575 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum576 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum577 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum575 (mem289 Elkies28.K28Z010.datum575 hm0) ⟨57992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum576 (mem289 Elkies28.K28Z010.datum576 hm1) ⟨57993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum577 (mem289 Elkies28.K28Z010.datum577 hm2) ⟨57994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143304

namespace Row143305
local instance : Fact (Nat.Prime 722047) := ⟨Elkies28.K28Z010.datum580.prime⟩
noncomputable def split : SplitData 722047 where
  t0 := Elkies28.K28Z010.datum580.translatedRoot
  t1 := Elkies28.K28Z010.datum581.translatedRoot
  t2 := Elkies28.K28Z010.datum582.translatedRoot
  exponent := Elkies28.K28Z010.datum580.exponent
  root0 := Elkies28.K28Z010.datum580.root
  root1 := Elkies28.K28Z010.datum581.root
  root2 := Elkies28.K28Z010.datum582.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143305)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57997, by decide⟩ ⟨57998, by decide⟩ ⟨57999, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143305) = [(57997, 2), (57998, 2), (57999, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum580 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum581 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum582 ∈ Elkies28.K28C289.rawData := by simp [Elkies28.K28C289.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum580 (mem289 Elkies28.K28Z010.datum580 hm0) ⟨57997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum581 (mem289 Elkies28.K28Z010.datum581 hm1) ⟨57998, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum582 (mem289 Elkies28.K28Z010.datum582 hm2) ⟨57999, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143305

namespace Row143306
local instance : Fact (Nat.Prime 722257) := ⟨Elkies28.K28Z010.datum592.prime⟩
noncomputable def split : SplitData 722257 where
  t0 := Elkies28.K28Z010.datum592.translatedRoot
  t1 := Elkies28.K28Z010.datum593.translatedRoot
  t2 := Elkies28.K28Z010.datum594.translatedRoot
  exponent := Elkies28.K28Z010.datum592.exponent
  root0 := Elkies28.K28Z010.datum592.root
  root1 := Elkies28.K28Z010.datum593.root
  root2 := Elkies28.K28Z010.datum594.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143306)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58009, by decide⟩ ⟨58010, by decide⟩ ⟨58011, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143306) = [(58009, 2), (58010, 2), (58011, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum592 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum593 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum594 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum592 (mem290 Elkies28.K28Z010.datum592 hm0) ⟨58009, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum593 (mem290 Elkies28.K28Z010.datum593 hm1) ⟨58010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum594 (mem290 Elkies28.K28Z010.datum594 hm2) ⟨58011, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143306

namespace Row143307
local instance : Fact (Nat.Prime 722353) := ⟨Elkies28.K28Z010.datum600.prime⟩
noncomputable def split : SplitData 722353 where
  t0 := Elkies28.K28Z010.datum600.translatedRoot
  t1 := Elkies28.K28Z010.datum601.translatedRoot
  t2 := Elkies28.K28Z010.datum602.translatedRoot
  exponent := Elkies28.K28Z010.datum600.exponent
  root0 := Elkies28.K28Z010.datum600.root
  root1 := Elkies28.K28Z010.datum601.root
  root2 := Elkies28.K28Z010.datum602.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143307)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58017, by decide⟩ ⟨58018, by decide⟩ ⟨58019, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143307) = [(58017, 2), (58018, 2), (58019, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum600 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum601 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum602 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum600 (mem290 Elkies28.K28Z010.datum600 hm0) ⟨58017, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum601 (mem290 Elkies28.K28Z010.datum601 hm1) ⟨58018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum602 (mem290 Elkies28.K28Z010.datum602 hm2) ⟨58019, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143307

namespace Row143308
local instance : Fact (Nat.Prime 722509) := ⟨Elkies28.K28Z010.datum609.prime⟩
noncomputable def split : SplitData 722509 where
  t0 := Elkies28.K28Z010.datum609.translatedRoot
  t1 := Elkies28.K28Z010.datum610.translatedRoot
  t2 := Elkies28.K28Z010.datum611.translatedRoot
  exponent := Elkies28.K28Z010.datum609.exponent
  root0 := Elkies28.K28Z010.datum609.root
  root1 := Elkies28.K28Z010.datum610.root
  root2 := Elkies28.K28Z010.datum611.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143308)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58026, by decide⟩ ⟨58027, by decide⟩ ⟨58028, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143308) = [(58026, 2), (58027, 2), (58028, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum609 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum610 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum611 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum609 (mem290 Elkies28.K28Z010.datum609 hm0) ⟨58026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum610 (mem290 Elkies28.K28Z010.datum610 hm1) ⟨58027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum611 (mem290 Elkies28.K28Z010.datum611 hm2) ⟨58028, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143308

namespace Row143309
local instance : Fact (Nat.Prime 722599) := ⟨Elkies28.K28Z010.datum615.prime⟩
noncomputable def split : SplitData 722599 where
  t0 := Elkies28.K28Z010.datum615.translatedRoot
  t1 := Elkies28.K28Z010.datum616.translatedRoot
  t2 := Elkies28.K28Z010.datum617.translatedRoot
  exponent := Elkies28.K28Z010.datum615.exponent
  root0 := Elkies28.K28Z010.datum615.root
  root1 := Elkies28.K28Z010.datum616.root
  root2 := Elkies28.K28Z010.datum617.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143309)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58032, by decide⟩ ⟨58033, by decide⟩ ⟨58034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143309) = [(58032, 2), (58033, 2), (58034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum615 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum616 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum617 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum615 (mem290 Elkies28.K28Z010.datum615 hm0) ⟨58032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum616 (mem290 Elkies28.K28Z010.datum616 hm1) ⟨58033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum617 (mem290 Elkies28.K28Z010.datum617 hm2) ⟨58034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143309

namespace Row143310
local instance : Fact (Nat.Prime 722611) := ⟨Elkies28.K28Z010.datum618.prime⟩
noncomputable def split : SplitData 722611 where
  t0 := Elkies28.K28Z010.datum618.translatedRoot
  t1 := Elkies28.K28Z010.datum619.translatedRoot
  t2 := Elkies28.K28Z010.datum620.translatedRoot
  exponent := Elkies28.K28Z010.datum618.exponent
  root0 := Elkies28.K28Z010.datum618.root
  root1 := Elkies28.K28Z010.datum619.root
  root2 := Elkies28.K28Z010.datum620.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143310)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58035, by decide⟩ ⟨58036, by decide⟩ ⟨58037, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143310) = [(58035, 2), (58036, 2), (58037, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum618 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum619 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum620 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum618 (mem290 Elkies28.K28Z010.datum618 hm0) ⟨58035, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum619 (mem290 Elkies28.K28Z010.datum619 hm1) ⟨58036, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum620 (mem290 Elkies28.K28Z010.datum620 hm2) ⟨58037, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143310

namespace Row143311
local instance : Fact (Nat.Prime 722713) := ⟨Elkies28.K28Z010.datum622.prime⟩
noncomputable def split : SplitData 722713 where
  t0 := Elkies28.K28Z010.datum622.translatedRoot
  t1 := Elkies28.K28Z010.datum623.translatedRoot
  t2 := Elkies28.K28Z010.datum624.translatedRoot
  exponent := Elkies28.K28Z010.datum622.exponent
  root0 := Elkies28.K28Z010.datum622.root
  root1 := Elkies28.K28Z010.datum623.root
  root2 := Elkies28.K28Z010.datum624.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143311)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58039, by decide⟩ ⟨58040, by decide⟩ ⟨58041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143311) = [(58039, 2), (58040, 2), (58041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum622 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum623 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum624 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum622 (mem290 Elkies28.K28Z010.datum622 hm0) ⟨58039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum623 (mem290 Elkies28.K28Z010.datum623 hm1) ⟨58040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum624 (mem290 Elkies28.K28Z010.datum624 hm2) ⟨58041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143311

namespace Row143312
local instance : Fact (Nat.Prime 722737) := ⟨Elkies28.K28Z010.datum625.prime⟩
noncomputable def split : SplitData 722737 where
  t0 := Elkies28.K28Z010.datum625.translatedRoot
  t1 := Elkies28.K28Z010.datum626.translatedRoot
  t2 := Elkies28.K28Z010.datum627.translatedRoot
  exponent := Elkies28.K28Z010.datum625.exponent
  root0 := Elkies28.K28Z010.datum625.root
  root1 := Elkies28.K28Z010.datum626.root
  root2 := Elkies28.K28Z010.datum627.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143312)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58042, by decide⟩ ⟨58043, by decide⟩ ⟨58044, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143312) = [(58042, 2), (58043, 2), (58044, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum625 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum626 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum627 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum625 (mem290 Elkies28.K28Z010.datum625 hm0) ⟨58042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum626 (mem290 Elkies28.K28Z010.datum626 hm1) ⟨58043, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum627 (mem290 Elkies28.K28Z010.datum627 hm2) ⟨58044, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143312

namespace Row143313
local instance : Fact (Nat.Prime 722807) := ⟨Elkies28.K28Z010.datum631.prime⟩
noncomputable def split : SplitData 722807 where
  t0 := Elkies28.K28Z010.datum631.translatedRoot
  t1 := Elkies28.K28Z010.datum632.translatedRoot
  t2 := Elkies28.K28Z010.datum633.translatedRoot
  exponent := Elkies28.K28Z010.datum631.exponent
  root0 := Elkies28.K28Z010.datum631.root
  root1 := Elkies28.K28Z010.datum632.root
  root2 := Elkies28.K28Z010.datum633.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143313)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58048, by decide⟩ ⟨58049, by decide⟩ ⟨58050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143313) = [(58048, 2), (58049, 2), (58050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum631 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum632 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum633 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum631 (mem290 Elkies28.K28Z010.datum631 hm0) ⟨58048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum632 (mem290 Elkies28.K28Z010.datum632 hm1) ⟨58049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum633 (mem290 Elkies28.K28Z010.datum633 hm2) ⟨58050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143313

namespace Row143314
local instance : Fact (Nat.Prime 723053) := ⟨Elkies28.K28Z010.datum644.prime⟩
noncomputable def split : SplitData 723053 where
  t0 := Elkies28.K28Z010.datum644.translatedRoot
  t1 := Elkies28.K28Z010.datum645.translatedRoot
  t2 := Elkies28.K28Z010.datum646.translatedRoot
  exponent := Elkies28.K28Z010.datum644.exponent
  root0 := Elkies28.K28Z010.datum644.root
  root1 := Elkies28.K28Z010.datum645.root
  root2 := Elkies28.K28Z010.datum646.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143314)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58061, by decide⟩ ⟨58062, by decide⟩ ⟨58063, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143314) = [(58061, 2), (58062, 2), (58063, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum644 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum645 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum646 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum644 (mem290 Elkies28.K28Z010.datum644 hm0) ⟨58061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum645 (mem290 Elkies28.K28Z010.datum645 hm1) ⟨58062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum646 (mem290 Elkies28.K28Z010.datum646 hm2) ⟨58063, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143314

namespace Row143315
local instance : Fact (Nat.Prime 723119) := ⟨Elkies28.K28Z010.datum652.prime⟩
noncomputable def split : SplitData 723119 where
  t0 := Elkies28.K28Z010.datum652.translatedRoot
  t1 := Elkies28.K28Z010.datum653.translatedRoot
  t2 := Elkies28.K28Z010.datum654.translatedRoot
  exponent := Elkies28.K28Z010.datum652.exponent
  root0 := Elkies28.K28Z010.datum652.root
  root1 := Elkies28.K28Z010.datum653.root
  root2 := Elkies28.K28Z010.datum654.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143315)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58069, by decide⟩ ⟨58070, by decide⟩ ⟨58071, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143315) = [(58069, 2), (58070, 2), (58071, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum652 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum653 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum654 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum652 (mem290 Elkies28.K28Z010.datum652 hm0) ⟨58069, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum653 (mem290 Elkies28.K28Z010.datum653 hm1) ⟨58070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum654 (mem290 Elkies28.K28Z010.datum654 hm2) ⟨58071, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143315

namespace Row143316
local instance : Fact (Nat.Prime 723169) := ⟨Elkies28.K28Z010.datum657.prime⟩
noncomputable def split : SplitData 723169 where
  t0 := Elkies28.K28Z010.datum657.translatedRoot
  t1 := Elkies28.K28Z010.datum658.translatedRoot
  t2 := Elkies28.K28Z010.datum659.translatedRoot
  exponent := Elkies28.K28Z010.datum657.exponent
  root0 := Elkies28.K28Z010.datum657.root
  root1 := Elkies28.K28Z010.datum658.root
  root2 := Elkies28.K28Z010.datum659.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143316)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58074, by decide⟩ ⟨58075, by decide⟩ ⟨58076, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143316) = [(58074, 2), (58075, 2), (58076, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum657 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum658 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum659 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum657 (mem290 Elkies28.K28Z010.datum657 hm0) ⟨58074, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum658 (mem290 Elkies28.K28Z010.datum658 hm1) ⟨58075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum659 (mem290 Elkies28.K28Z010.datum659 hm2) ⟨58076, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143316

namespace Row143317
local instance : Fact (Nat.Prime 723227) := ⟨Elkies28.K28Z010.datum660.prime⟩
noncomputable def split : SplitData 723227 where
  t0 := Elkies28.K28Z010.datum660.translatedRoot
  t1 := Elkies28.K28Z010.datum661.translatedRoot
  t2 := Elkies28.K28Z010.datum662.translatedRoot
  exponent := Elkies28.K28Z010.datum660.exponent
  root0 := Elkies28.K28Z010.datum660.root
  root1 := Elkies28.K28Z010.datum661.root
  root2 := Elkies28.K28Z010.datum662.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143317)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58077, by decide⟩ ⟨58078, by decide⟩ ⟨58079, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143317) = [(58077, 2), (58078, 2), (58079, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum660 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum661 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum662 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum660 (mem290 Elkies28.K28Z010.datum660 hm0) ⟨58077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum661 (mem290 Elkies28.K28Z010.datum661 hm1) ⟨58078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum662 (mem290 Elkies28.K28Z010.datum662 hm2) ⟨58079, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143317

namespace Row143318
local instance : Fact (Nat.Prime 723257) := ⟨Elkies28.K28Z010.datum663.prime⟩
noncomputable def split : SplitData 723257 where
  t0 := Elkies28.K28Z010.datum663.translatedRoot
  t1 := Elkies28.K28Z010.datum664.translatedRoot
  t2 := Elkies28.K28Z010.datum665.translatedRoot
  exponent := Elkies28.K28Z010.datum663.exponent
  root0 := Elkies28.K28Z010.datum663.root
  root1 := Elkies28.K28Z010.datum664.root
  root2 := Elkies28.K28Z010.datum665.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143318)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58080, by decide⟩ ⟨58081, by decide⟩ ⟨58082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143318) = [(58080, 2), (58081, 2), (58082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum663 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum664 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum665 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum663 (mem290 Elkies28.K28Z010.datum663 hm0) ⟨58080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum664 (mem290 Elkies28.K28Z010.datum664 hm1) ⟨58081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum665 (mem290 Elkies28.K28Z010.datum665 hm2) ⟨58082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143318

namespace Row143319
local instance : Fact (Nat.Prime 723259) := ⟨Elkies28.K28Z010.datum666.prime⟩
noncomputable def split : SplitData 723259 where
  t0 := Elkies28.K28Z010.datum666.translatedRoot
  t1 := Elkies28.K28Z010.datum667.translatedRoot
  t2 := Elkies28.K28Z010.datum668.translatedRoot
  exponent := Elkies28.K28Z010.datum666.exponent
  root0 := Elkies28.K28Z010.datum666.root
  root1 := Elkies28.K28Z010.datum667.root
  root2 := Elkies28.K28Z010.datum668.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143319)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58083, by decide⟩ ⟨58084, by decide⟩ ⟨58085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143319) = [(58083, 2), (58084, 2), (58085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum666 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum667 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum668 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum666 (mem290 Elkies28.K28Z010.datum666 hm0) ⟨58083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum667 (mem290 Elkies28.K28Z010.datum667 hm1) ⟨58084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum668 (mem290 Elkies28.K28Z010.datum668 hm2) ⟨58085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143319

namespace Row143320
local instance : Fact (Nat.Prime 723319) := ⟨Elkies28.K28Z010.datum671.prime⟩
noncomputable def split : SplitData 723319 where
  t0 := Elkies28.K28Z010.datum671.translatedRoot
  t1 := Elkies28.K28Z010.datum672.translatedRoot
  t2 := Elkies28.K28Z010.datum673.translatedRoot
  exponent := Elkies28.K28Z010.datum671.exponent
  root0 := Elkies28.K28Z010.datum671.root
  root1 := Elkies28.K28Z010.datum672.root
  root2 := Elkies28.K28Z010.datum673.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143320)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58088, by decide⟩ ⟨58089, by decide⟩ ⟨58090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143320) = [(58088, 2), (58089, 2), (58090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum671 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum672 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum673 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum671 (mem290 Elkies28.K28Z010.datum671 hm0) ⟨58088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum672 (mem290 Elkies28.K28Z010.datum672 hm1) ⟨58089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum673 (mem290 Elkies28.K28Z010.datum673 hm2) ⟨58090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143320

namespace Row143321
local instance : Fact (Nat.Prime 723361) := ⟨Elkies28.K28Z010.datum675.prime⟩
noncomputable def split : SplitData 723361 where
  t0 := Elkies28.K28Z010.datum675.translatedRoot
  t1 := Elkies28.K28Z010.datum676.translatedRoot
  t2 := Elkies28.K28Z010.datum677.translatedRoot
  exponent := Elkies28.K28Z010.datum675.exponent
  root0 := Elkies28.K28Z010.datum675.root
  root1 := Elkies28.K28Z010.datum676.root
  root2 := Elkies28.K28Z010.datum677.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143321)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58092, by decide⟩ ⟨58093, by decide⟩ ⟨58094, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143321) = [(58092, 2), (58093, 2), (58094, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum675 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum676 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum677 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum675 (mem290 Elkies28.K28Z010.datum675 hm0) ⟨58092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum676 (mem290 Elkies28.K28Z010.datum676 hm1) ⟨58093, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum677 (mem290 Elkies28.K28Z010.datum677 hm2) ⟨58094, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143321

namespace Row143322
local instance : Fact (Nat.Prime 723553) := ⟨Elkies28.K28Z010.datum687.prime⟩
noncomputable def split : SplitData 723553 where
  t0 := Elkies28.K28Z010.datum687.translatedRoot
  t1 := Elkies28.K28Z010.datum688.translatedRoot
  t2 := Elkies28.K28Z010.datum689.translatedRoot
  exponent := Elkies28.K28Z010.datum687.exponent
  root0 := Elkies28.K28Z010.datum687.root
  root1 := Elkies28.K28Z010.datum688.root
  root2 := Elkies28.K28Z010.datum689.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143322)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58104, by decide⟩ ⟨58105, by decide⟩ ⟨58106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143322) = [(58104, 2), (58105, 2), (58106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum687 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum688 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum689 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum687 (mem290 Elkies28.K28Z010.datum687 hm0) ⟨58104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum688 (mem290 Elkies28.K28Z010.datum688 hm1) ⟨58105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum689 (mem290 Elkies28.K28Z010.datum689 hm2) ⟨58106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143322

namespace Row143323
local instance : Fact (Nat.Prime 723727) := ⟨Elkies28.K28Z010.datum695.prime⟩
noncomputable def split : SplitData 723727 where
  t0 := Elkies28.K28Z010.datum695.translatedRoot
  t1 := Elkies28.K28Z010.datum696.translatedRoot
  t2 := Elkies28.K28Z010.datum697.translatedRoot
  exponent := Elkies28.K28Z010.datum695.exponent
  root0 := Elkies28.K28Z010.datum695.root
  root1 := Elkies28.K28Z010.datum696.root
  root2 := Elkies28.K28Z010.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143323)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58112, by decide⟩ ⟨58113, by decide⟩ ⟨58114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143323) = [(58112, 2), (58113, 2), (58114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum695 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum696 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum697 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum695 (mem290 Elkies28.K28Z010.datum695 hm0) ⟨58112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum696 (mem290 Elkies28.K28Z010.datum696 hm1) ⟨58113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum697 (mem290 Elkies28.K28Z010.datum697 hm2) ⟨58114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143323

namespace Row143324
local instance : Fact (Nat.Prime 724021) := ⟨Elkies28.K28Z010.datum714.prime⟩
noncomputable def split : SplitData 724021 where
  t0 := Elkies28.K28Z010.datum714.translatedRoot
  t1 := Elkies28.K28Z010.datum715.translatedRoot
  t2 := Elkies28.K28Z010.datum716.translatedRoot
  exponent := Elkies28.K28Z010.datum714.exponent
  root0 := Elkies28.K28Z010.datum714.root
  root1 := Elkies28.K28Z010.datum715.root
  root2 := Elkies28.K28Z010.datum716.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143324)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58131, by decide⟩ ⟨58132, by decide⟩ ⟨58133, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143324) = [(58131, 2), (58132, 2), (58133, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum714 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum715 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum716 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum714 (mem290 Elkies28.K28Z010.datum714 hm0) ⟨58131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum715 (mem290 Elkies28.K28Z010.datum715 hm1) ⟨58132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum716 (mem290 Elkies28.K28Z010.datum716 hm2) ⟨58133, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143324

namespace Row143325
local instance : Fact (Nat.Prime 724153) := ⟨Elkies28.K28Z010.datum720.prime⟩
noncomputable def split : SplitData 724153 where
  t0 := Elkies28.K28Z010.datum720.translatedRoot
  t1 := Elkies28.K28Z010.datum721.translatedRoot
  t2 := Elkies28.K28Z010.datum722.translatedRoot
  exponent := Elkies28.K28Z010.datum720.exponent
  root0 := Elkies28.K28Z010.datum720.root
  root1 := Elkies28.K28Z010.datum721.root
  root2 := Elkies28.K28Z010.datum722.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143325)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58137, by decide⟩ ⟨58138, by decide⟩ ⟨58139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143325) = [(58137, 2), (58138, 2), (58139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum720 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum721 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum722 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum720 (mem290 Elkies28.K28Z010.datum720 hm0) ⟨58137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum721 (mem290 Elkies28.K28Z010.datum721 hm1) ⟨58138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum722 (mem290 Elkies28.K28Z010.datum722 hm2) ⟨58139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143325

namespace Row143326
local instance : Fact (Nat.Prime 724219) := ⟨Elkies28.K28Z010.datum725.prime⟩
noncomputable def split : SplitData 724219 where
  t0 := Elkies28.K28Z010.datum725.translatedRoot
  t1 := Elkies28.K28Z010.datum726.translatedRoot
  t2 := Elkies28.K28Z010.datum727.translatedRoot
  exponent := Elkies28.K28Z010.datum725.exponent
  root0 := Elkies28.K28Z010.datum725.root
  root1 := Elkies28.K28Z010.datum726.root
  root2 := Elkies28.K28Z010.datum727.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143326)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58142, by decide⟩ ⟨58143, by decide⟩ ⟨58144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143326) = [(58142, 2), (58143, 2), (58144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum725 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum726 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum727 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum725 (mem290 Elkies28.K28Z010.datum725 hm0) ⟨58142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum726 (mem290 Elkies28.K28Z010.datum726 hm1) ⟨58143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum727 (mem290 Elkies28.K28Z010.datum727 hm2) ⟨58144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143326

namespace Row143327
local instance : Fact (Nat.Prime 724291) := ⟨Elkies28.K28Z010.datum729.prime⟩
noncomputable def split : SplitData 724291 where
  t0 := Elkies28.K28Z010.datum729.translatedRoot
  t1 := Elkies28.K28Z010.datum730.translatedRoot
  t2 := Elkies28.K28Z010.datum731.translatedRoot
  exponent := Elkies28.K28Z010.datum729.exponent
  root0 := Elkies28.K28Z010.datum729.root
  root1 := Elkies28.K28Z010.datum730.root
  root2 := Elkies28.K28Z010.datum731.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143327)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58146, by decide⟩ ⟨58147, by decide⟩ ⟨58148, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143327) = [(58146, 2), (58147, 2), (58148, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum729 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum730 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum731 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum729 (mem290 Elkies28.K28Z010.datum729 hm0) ⟨58146, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum730 (mem290 Elkies28.K28Z010.datum730 hm1) ⟨58147, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum731 (mem290 Elkies28.K28Z010.datum731 hm2) ⟨58148, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143327

namespace Row143328
local instance : Fact (Nat.Prime 724459) := ⟨Elkies28.K28Z010.datum736.prime⟩
noncomputable def split : SplitData 724459 where
  t0 := Elkies28.K28Z010.datum736.translatedRoot
  t1 := Elkies28.K28Z010.datum737.translatedRoot
  t2 := Elkies28.K28Z010.datum738.translatedRoot
  exponent := Elkies28.K28Z010.datum736.exponent
  root0 := Elkies28.K28Z010.datum736.root
  root1 := Elkies28.K28Z010.datum737.root
  root2 := Elkies28.K28Z010.datum738.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143328)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58153, by decide⟩ ⟨58154, by decide⟩ ⟨58155, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143328) = [(58153, 2), (58154, 2), (58155, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum736 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum737 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum738 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum736 (mem290 Elkies28.K28Z010.datum736 hm0) ⟨58153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum737 (mem290 Elkies28.K28Z010.datum737 hm1) ⟨58154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum738 (mem290 Elkies28.K28Z010.datum738 hm2) ⟨58155, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143328

namespace Row143329
local instance : Fact (Nat.Prime 724469) := ⟨Elkies28.K28Z010.datum739.prime⟩
noncomputable def split : SplitData 724469 where
  t0 := Elkies28.K28Z010.datum739.translatedRoot
  t1 := Elkies28.K28Z010.datum740.translatedRoot
  t2 := Elkies28.K28Z010.datum741.translatedRoot
  exponent := Elkies28.K28Z010.datum739.exponent
  root0 := Elkies28.K28Z010.datum739.root
  root1 := Elkies28.K28Z010.datum740.root
  root2 := Elkies28.K28Z010.datum741.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143329)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58156, by decide⟩ ⟨58157, by decide⟩ ⟨58158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143329) = [(58156, 2), (58157, 2), (58158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum739 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum740 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum741 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum739 (mem290 Elkies28.K28Z010.datum739 hm0) ⟨58156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum740 (mem290 Elkies28.K28Z010.datum740 hm1) ⟨58157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum741 (mem290 Elkies28.K28Z010.datum741 hm2) ⟨58158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143329

namespace Row143330
local instance : Fact (Nat.Prime 724513) := ⟨Elkies28.K28Z010.datum743.prime⟩
noncomputable def split : SplitData 724513 where
  t0 := Elkies28.K28Z010.datum743.translatedRoot
  t1 := Elkies28.K28Z010.datum744.translatedRoot
  t2 := Elkies28.K28Z010.datum745.translatedRoot
  exponent := Elkies28.K28Z010.datum743.exponent
  root0 := Elkies28.K28Z010.datum743.root
  root1 := Elkies28.K28Z010.datum744.root
  root2 := Elkies28.K28Z010.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143330)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58160, by decide⟩ ⟨58161, by decide⟩ ⟨58162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143330) = [(58160, 2), (58161, 2), (58162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum743 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum744 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum745 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum743 (mem290 Elkies28.K28Z010.datum743 hm0) ⟨58160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum744 (mem290 Elkies28.K28Z010.datum744 hm1) ⟨58161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum745 (mem290 Elkies28.K28Z010.datum745 hm2) ⟨58162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143330

namespace Row143331
local instance : Fact (Nat.Prime 724621) := ⟨Elkies28.K28Z010.datum753.prime⟩
noncomputable def split : SplitData 724621 where
  t0 := Elkies28.K28Z010.datum753.translatedRoot
  t1 := Elkies28.K28Z010.datum754.translatedRoot
  t2 := Elkies28.K28Z010.datum755.translatedRoot
  exponent := Elkies28.K28Z010.datum753.exponent
  root0 := Elkies28.K28Z010.datum753.root
  root1 := Elkies28.K28Z010.datum754.root
  root2 := Elkies28.K28Z010.datum755.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143331)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58170, by decide⟩ ⟨58171, by decide⟩ ⟨58172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143331) = [(58170, 2), (58171, 2), (58172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum753 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum754 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum755 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum753 (mem290 Elkies28.K28Z010.datum753 hm0) ⟨58170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum754 (mem290 Elkies28.K28Z010.datum754 hm1) ⟨58171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum755 (mem290 Elkies28.K28Z010.datum755 hm2) ⟨58172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143331

namespace Row143332
local instance : Fact (Nat.Prime 724721) := ⟨Elkies28.K28Z010.datum761.prime⟩
noncomputable def split : SplitData 724721 where
  t0 := Elkies28.K28Z010.datum761.translatedRoot
  t1 := Elkies28.K28Z010.datum762.translatedRoot
  t2 := Elkies28.K28Z010.datum763.translatedRoot
  exponent := Elkies28.K28Z010.datum761.exponent
  root0 := Elkies28.K28Z010.datum761.root
  root1 := Elkies28.K28Z010.datum762.root
  root2 := Elkies28.K28Z010.datum763.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143332)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58178, by decide⟩ ⟨58179, by decide⟩ ⟨58180, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143332) = [(58178, 2), (58179, 2), (58180, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum761 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum762 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum763 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum761 (mem290 Elkies28.K28Z010.datum761 hm0) ⟨58178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum762 (mem290 Elkies28.K28Z010.datum762 hm1) ⟨58179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum763 (mem290 Elkies28.K28Z010.datum763 hm2) ⟨58180, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143332

namespace Row143333
local instance : Fact (Nat.Prime 724747) := ⟨Elkies28.K28Z010.datum766.prime⟩
noncomputable def split : SplitData 724747 where
  t0 := Elkies28.K28Z010.datum766.translatedRoot
  t1 := Elkies28.K28Z010.datum767.translatedRoot
  t2 := Elkies28.K28Z010.datum768.translatedRoot
  exponent := Elkies28.K28Z010.datum766.exponent
  root0 := Elkies28.K28Z010.datum766.root
  root1 := Elkies28.K28Z010.datum767.root
  root2 := Elkies28.K28Z010.datum768.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143333)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58183, by decide⟩ ⟨58184, by decide⟩ ⟨58185, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143333) = [(58183, 2), (58184, 2), (58185, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum766 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum767 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum768 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum766 (mem290 Elkies28.K28Z010.datum766 hm0) ⟨58183, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum767 (mem290 Elkies28.K28Z010.datum767 hm1) ⟨58184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum768 (mem290 Elkies28.K28Z010.datum768 hm2) ⟨58185, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143333

namespace Row143334
local instance : Fact (Nat.Prime 724777) := ⟨Elkies28.K28Z010.datum771.prime⟩
noncomputable def split : SplitData 724777 where
  t0 := Elkies28.K28Z010.datum771.translatedRoot
  t1 := Elkies28.K28Z010.datum772.translatedRoot
  t2 := Elkies28.K28Z010.datum773.translatedRoot
  exponent := Elkies28.K28Z010.datum771.exponent
  root0 := Elkies28.K28Z010.datum771.root
  root1 := Elkies28.K28Z010.datum772.root
  root2 := Elkies28.K28Z010.datum773.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143334)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58188, by decide⟩ ⟨58189, by decide⟩ ⟨58190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143334) = [(58188, 2), (58189, 2), (58190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum771 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum772 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum773 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum771 (mem290 Elkies28.K28Z010.datum771 hm0) ⟨58188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum772 (mem290 Elkies28.K28Z010.datum772 hm1) ⟨58189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum773 (mem290 Elkies28.K28Z010.datum773 hm2) ⟨58190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143334

namespace Row143335
local instance : Fact (Nat.Prime 724781) := ⟨Elkies28.K28Z010.datum774.prime⟩
noncomputable def split : SplitData 724781 where
  t0 := Elkies28.K28Z010.datum774.translatedRoot
  t1 := Elkies28.K28Z010.datum775.translatedRoot
  t2 := Elkies28.K28Z010.datum776.translatedRoot
  exponent := Elkies28.K28Z010.datum774.exponent
  root0 := Elkies28.K28Z010.datum774.root
  root1 := Elkies28.K28Z010.datum775.root
  root2 := Elkies28.K28Z010.datum776.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143335)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58191, by decide⟩ ⟨58192, by decide⟩ ⟨58193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143335) = [(58191, 2), (58192, 2), (58193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum774 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum775 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum776 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum774 (mem290 Elkies28.K28Z010.datum774 hm0) ⟨58191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum775 (mem290 Elkies28.K28Z010.datum775 hm1) ⟨58192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum776 (mem290 Elkies28.K28Z010.datum776 hm2) ⟨58193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143335

namespace Row143336
local instance : Fact (Nat.Prime 724879) := ⟨Elkies28.K28Z010.datum781.prime⟩
noncomputable def split : SplitData 724879 where
  t0 := Elkies28.K28Z010.datum781.translatedRoot
  t1 := Elkies28.K28Z010.datum782.translatedRoot
  t2 := Elkies28.K28Z010.datum783.translatedRoot
  exponent := Elkies28.K28Z010.datum781.exponent
  root0 := Elkies28.K28Z010.datum781.root
  root1 := Elkies28.K28Z010.datum782.root
  root2 := Elkies28.K28Z010.datum783.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143336)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58198, by decide⟩ ⟨58199, by decide⟩ ⟨58200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143336) = [(58198, 2), (58199, 2), (58200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum781 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum782 ∈ Elkies28.K28C290.rawData := by simp [Elkies28.K28C290.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum783 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum781 (mem290 Elkies28.K28Z010.datum781 hm0) ⟨58198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum782 (mem290 Elkies28.K28Z010.datum782 hm1) ⟨58199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum783 (mem291 Elkies28.K28Z010.datum783 hm2) ⟨58200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143336

namespace Row143337
local instance : Fact (Nat.Prime 724993) := ⟨Elkies28.K28Z010.datum788.prime⟩
noncomputable def split : SplitData 724993 where
  t0 := Elkies28.K28Z010.datum788.translatedRoot
  t1 := Elkies28.K28Z010.datum789.translatedRoot
  t2 := Elkies28.K28Z010.datum790.translatedRoot
  exponent := Elkies28.K28Z010.datum788.exponent
  root0 := Elkies28.K28Z010.datum788.root
  root1 := Elkies28.K28Z010.datum789.root
  root2 := Elkies28.K28Z010.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143337)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58205, by decide⟩ ⟨58206, by decide⟩ ⟨58207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143337) = [(58205, 2), (58206, 2), (58207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum788 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum789 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum790 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum788 (mem291 Elkies28.K28Z010.datum788 hm0) ⟨58205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum789 (mem291 Elkies28.K28Z010.datum789 hm1) ⟨58206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum790 (mem291 Elkies28.K28Z010.datum790 hm2) ⟨58207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143337

namespace Row143338
local instance : Fact (Nat.Prime 725147) := ⟨Elkies28.K28Z010.datum796.prime⟩
noncomputable def split : SplitData 725147 where
  t0 := Elkies28.K28Z010.datum796.translatedRoot
  t1 := Elkies28.K28Z010.datum797.translatedRoot
  t2 := Elkies28.K28Z010.datum798.translatedRoot
  exponent := Elkies28.K28Z010.datum796.exponent
  root0 := Elkies28.K28Z010.datum796.root
  root1 := Elkies28.K28Z010.datum797.root
  root2 := Elkies28.K28Z010.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143338)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58213, by decide⟩ ⟨58214, by decide⟩ ⟨58215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143338) = [(58213, 2), (58214, 2), (58215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum796 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum797 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum798 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum796 (mem291 Elkies28.K28Z010.datum796 hm0) ⟨58213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum797 (mem291 Elkies28.K28Z010.datum797 hm1) ⟨58214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum798 (mem291 Elkies28.K28Z010.datum798 hm2) ⟨58215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143338

namespace Row143339
local instance : Fact (Nat.Prime 725149) := ⟨Elkies28.K28Z010.datum799.prime⟩
noncomputable def split : SplitData 725149 where
  t0 := Elkies28.K28Z010.datum799.translatedRoot
  t1 := Elkies28.K28Z010.datum800.translatedRoot
  t2 := Elkies28.K28Z010.datum801.translatedRoot
  exponent := Elkies28.K28Z010.datum799.exponent
  root0 := Elkies28.K28Z010.datum799.root
  root1 := Elkies28.K28Z010.datum800.root
  root2 := Elkies28.K28Z010.datum801.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143339)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58216, by decide⟩ ⟨58217, by decide⟩ ⟨58218, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143339) = [(58216, 2), (58217, 2), (58218, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum799 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum800 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum801 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum799 (mem291 Elkies28.K28Z010.datum799 hm0) ⟨58216, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum800 (mem291 Elkies28.K28Z010.datum800 hm1) ⟨58217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum801 (mem291 Elkies28.K28Z010.datum801 hm2) ⟨58218, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143339

namespace Row143340
local instance : Fact (Nat.Prime 725189) := ⟨Elkies28.K28Z010.datum803.prime⟩
noncomputable def split : SplitData 725189 where
  t0 := Elkies28.K28Z010.datum803.translatedRoot
  t1 := Elkies28.K28Z010.datum804.translatedRoot
  t2 := Elkies28.K28Z010.datum805.translatedRoot
  exponent := Elkies28.K28Z010.datum803.exponent
  root0 := Elkies28.K28Z010.datum803.root
  root1 := Elkies28.K28Z010.datum804.root
  root2 := Elkies28.K28Z010.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143340)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58220, by decide⟩ ⟨58221, by decide⟩ ⟨58222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143340) = [(58220, 2), (58221, 2), (58222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum803 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum804 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum805 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum803 (mem291 Elkies28.K28Z010.datum803 hm0) ⟨58220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum804 (mem291 Elkies28.K28Z010.datum804 hm1) ⟨58221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum805 (mem291 Elkies28.K28Z010.datum805 hm2) ⟨58222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143340

namespace Row143341
local instance : Fact (Nat.Prime 725201) := ⟨Elkies28.K28Z010.datum806.prime⟩
noncomputable def split : SplitData 725201 where
  t0 := Elkies28.K28Z010.datum806.translatedRoot
  t1 := Elkies28.K28Z010.datum807.translatedRoot
  t2 := Elkies28.K28Z010.datum808.translatedRoot
  exponent := Elkies28.K28Z010.datum806.exponent
  root0 := Elkies28.K28Z010.datum806.root
  root1 := Elkies28.K28Z010.datum807.root
  root2 := Elkies28.K28Z010.datum808.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143341)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58223, by decide⟩ ⟨58224, by decide⟩ ⟨58225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143341) = [(58223, 2), (58224, 2), (58225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum806 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum807 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum808 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum806 (mem291 Elkies28.K28Z010.datum806 hm0) ⟨58223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum807 (mem291 Elkies28.K28Z010.datum807 hm1) ⟨58224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum808 (mem291 Elkies28.K28Z010.datum808 hm2) ⟨58225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143341

namespace Row143342
local instance : Fact (Nat.Prime 725293) := ⟨Elkies28.K28Z010.datum811.prime⟩
noncomputable def split : SplitData 725293 where
  t0 := Elkies28.K28Z010.datum811.translatedRoot
  t1 := Elkies28.K28Z010.datum812.translatedRoot
  t2 := Elkies28.K28Z010.datum813.translatedRoot
  exponent := Elkies28.K28Z010.datum811.exponent
  root0 := Elkies28.K28Z010.datum811.root
  root1 := Elkies28.K28Z010.datum812.root
  root2 := Elkies28.K28Z010.datum813.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143342)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58228, by decide⟩ ⟨58229, by decide⟩ ⟨58230, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143342) = [(58228, 2), (58229, 2), (58230, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum811 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum812 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum813 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum811 (mem291 Elkies28.K28Z010.datum811 hm0) ⟨58228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum812 (mem291 Elkies28.K28Z010.datum812 hm1) ⟨58229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum813 (mem291 Elkies28.K28Z010.datum813 hm2) ⟨58230, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143342

namespace Row143343
local instance : Fact (Nat.Prime 725303) := ⟨Elkies28.K28Z010.datum814.prime⟩
noncomputable def split : SplitData 725303 where
  t0 := Elkies28.K28Z010.datum814.translatedRoot
  t1 := Elkies28.K28Z010.datum815.translatedRoot
  t2 := Elkies28.K28Z010.datum816.translatedRoot
  exponent := Elkies28.K28Z010.datum814.exponent
  root0 := Elkies28.K28Z010.datum814.root
  root1 := Elkies28.K28Z010.datum815.root
  root2 := Elkies28.K28Z010.datum816.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143343)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58231, by decide⟩ ⟨58232, by decide⟩ ⟨58233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143343) = [(58231, 2), (58232, 2), (58233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum814 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum815 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum816 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum814 (mem291 Elkies28.K28Z010.datum814 hm0) ⟨58231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum815 (mem291 Elkies28.K28Z010.datum815 hm1) ⟨58232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum816 (mem291 Elkies28.K28Z010.datum816 hm2) ⟨58233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143343

namespace Row143344
local instance : Fact (Nat.Prime 725341) := ⟨Elkies28.K28Z010.datum820.prime⟩
noncomputable def split : SplitData 725341 where
  t0 := Elkies28.K28Z010.datum820.translatedRoot
  t1 := Elkies28.K28Z010.datum821.translatedRoot
  t2 := Elkies28.K28Z010.datum822.translatedRoot
  exponent := Elkies28.K28Z010.datum820.exponent
  root0 := Elkies28.K28Z010.datum820.root
  root1 := Elkies28.K28Z010.datum821.root
  root2 := Elkies28.K28Z010.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143344)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58237, by decide⟩ ⟨58238, by decide⟩ ⟨58239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143344) = [(58237, 2), (58238, 2), (58239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum820 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum821 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum822 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum820 (mem291 Elkies28.K28Z010.datum820 hm0) ⟨58237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum821 (mem291 Elkies28.K28Z010.datum821 hm1) ⟨58238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum822 (mem291 Elkies28.K28Z010.datum822 hm2) ⟨58239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143344

namespace Row143345
local instance : Fact (Nat.Prime 725537) := ⟨Elkies28.K28Z010.datum831.prime⟩
noncomputable def split : SplitData 725537 where
  t0 := Elkies28.K28Z010.datum831.translatedRoot
  t1 := Elkies28.K28Z010.datum832.translatedRoot
  t2 := Elkies28.K28Z010.datum833.translatedRoot
  exponent := Elkies28.K28Z010.datum831.exponent
  root0 := Elkies28.K28Z010.datum831.root
  root1 := Elkies28.K28Z010.datum832.root
  root2 := Elkies28.K28Z010.datum833.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143345)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58248, by decide⟩ ⟨58249, by decide⟩ ⟨58250, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143345) = [(58248, 2), (58249, 2), (58250, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum831 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum832 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum833 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum831 (mem291 Elkies28.K28Z010.datum831 hm0) ⟨58248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum832 (mem291 Elkies28.K28Z010.datum832 hm1) ⟨58249, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum833 (mem291 Elkies28.K28Z010.datum833 hm2) ⟨58250, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143345

namespace Row143346
local instance : Fact (Nat.Prime 725603) := ⟨Elkies28.K28Z010.datum837.prime⟩
noncomputable def split : SplitData 725603 where
  t0 := Elkies28.K28Z010.datum837.translatedRoot
  t1 := Elkies28.K28Z010.datum838.translatedRoot
  t2 := Elkies28.K28Z010.datum839.translatedRoot
  exponent := Elkies28.K28Z010.datum837.exponent
  root0 := Elkies28.K28Z010.datum837.root
  root1 := Elkies28.K28Z010.datum838.root
  root2 := Elkies28.K28Z010.datum839.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143346)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58254, by decide⟩ ⟨58255, by decide⟩ ⟨58256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143346) = [(58254, 2), (58255, 2), (58256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum837 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum838 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum839 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum837 (mem291 Elkies28.K28Z010.datum837 hm0) ⟨58254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum838 (mem291 Elkies28.K28Z010.datum838 hm1) ⟨58255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum839 (mem291 Elkies28.K28Z010.datum839 hm2) ⟨58256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143346

namespace Row143347
local instance : Fact (Nat.Prime 725639) := ⟨Elkies28.K28Z010.datum840.prime⟩
noncomputable def split : SplitData 725639 where
  t0 := Elkies28.K28Z010.datum840.translatedRoot
  t1 := Elkies28.K28Z010.datum841.translatedRoot
  t2 := Elkies28.K28Z010.datum842.translatedRoot
  exponent := Elkies28.K28Z010.datum840.exponent
  root0 := Elkies28.K28Z010.datum840.root
  root1 := Elkies28.K28Z010.datum841.root
  root2 := Elkies28.K28Z010.datum842.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143347)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨58257, by decide⟩ ⟨58258, by decide⟩ ⟨58259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143347) = [(58257, 2), (58258, 2), (58259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum840 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum841 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum842 ∈ Elkies28.K28C291.rawData := by simp [Elkies28.K28C291.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum840 (mem291 Elkies28.K28Z010.datum840 hm0) ⟨58257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum841 (mem291 Elkies28.K28Z010.datum841 hm1) ⟨58258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum842 (mem291 Elkies28.K28Z010.datum842 hm2) ⟨58259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143347

def part000 : List (Fin 149155) := [rowFin 143248, rowFin 143249, rowFin 143250, rowFin 143251, rowFin 143252, rowFin 143253, rowFin 143254, rowFin 143255, rowFin 143256, rowFin 143257]

def part001 : List (Fin 149155) := [rowFin 143258, rowFin 143259, rowFin 143260, rowFin 143261, rowFin 143262, rowFin 143263, rowFin 143264, rowFin 143265, rowFin 143266, rowFin 143267]

def part002 : List (Fin 149155) := [rowFin 143268, rowFin 143269, rowFin 143270, rowFin 143271, rowFin 143272, rowFin 143273, rowFin 143274, rowFin 143275, rowFin 143276, rowFin 143277]

def part003 : List (Fin 149155) := [rowFin 143278, rowFin 143279, rowFin 143280, rowFin 143281, rowFin 143282, rowFin 143283, rowFin 143284, rowFin 143285, rowFin 143286, rowFin 143287]

def part004 : List (Fin 149155) := [rowFin 143288, rowFin 143289, rowFin 143290, rowFin 143291, rowFin 143292, rowFin 143293, rowFin 143294, rowFin 143295, rowFin 143296, rowFin 143297]

def part005 : List (Fin 149155) := [rowFin 143298, rowFin 143299, rowFin 143300, rowFin 143301, rowFin 143302, rowFin 143303, rowFin 143304, rowFin 143305, rowFin 143306, rowFin 143307]

def part006 : List (Fin 149155) := [rowFin 143308, rowFin 143309, rowFin 143310, rowFin 143311, rowFin 143312, rowFin 143313, rowFin 143314, rowFin 143315, rowFin 143316, rowFin 143317]

def part007 : List (Fin 149155) := [rowFin 143318, rowFin 143319, rowFin 143320, rowFin 143321, rowFin 143322, rowFin 143323, rowFin 143324, rowFin 143325, rowFin 143326, rowFin 143327]

def part008 : List (Fin 149155) := [rowFin 143328, rowFin 143329, rowFin 143330, rowFin 143331, rowFin 143332, rowFin 143333, rowFin 143334, rowFin 143335, rowFin 143336, rowFin 143337]

def part009 : List (Fin 149155) := [rowFin 143338, rowFin 143339, rowFin 143340, rowFin 143341, rowFin 143342, rowFin 143343, rowFin 143344, rowFin 143345, rowFin 143346, rowFin 143347]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143248.done (And.intro Row143249.done (And.intro Row143250.done (And.intro Row143251.done (And.intro Row143252.done (And.intro Row143253.done (And.intro Row143254.done (And.intro Row143255.done (And.intro Row143256.done (Row143257.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143258.done (And.intro Row143259.done (And.intro Row143260.done (And.intro Row143261.done (And.intro Row143262.done (And.intro Row143263.done (And.intro Row143264.done (And.intro Row143265.done (And.intro Row143266.done (Row143267.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143268.done (And.intro Row143269.done (And.intro Row143270.done (And.intro Row143271.done (And.intro Row143272.done (And.intro Row143273.done (And.intro Row143274.done (And.intro Row143275.done (And.intro Row143276.done (Row143277.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143278.done (And.intro Row143279.done (And.intro Row143280.done (And.intro Row143281.done (And.intro Row143282.done (And.intro Row143283.done (And.intro Row143284.done (And.intro Row143285.done (And.intro Row143286.done (Row143287.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143288.done (And.intro Row143289.done (And.intro Row143290.done (And.intro Row143291.done (And.intro Row143292.done (And.intro Row143293.done (And.intro Row143294.done (And.intro Row143295.done (And.intro Row143296.done (Row143297.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143298.done (And.intro Row143299.done (And.intro Row143300.done (And.intro Row143301.done (And.intro Row143302.done (And.intro Row143303.done (And.intro Row143304.done (And.intro Row143305.done (And.intro Row143306.done (Row143307.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143308.done (And.intro Row143309.done (And.intro Row143310.done (And.intro Row143311.done (And.intro Row143312.done (And.intro Row143313.done (And.intro Row143314.done (And.intro Row143315.done (And.intro Row143316.done (Row143317.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143318.done (And.intro Row143319.done (And.intro Row143320.done (And.intro Row143321.done (And.intro Row143322.done (And.intro Row143323.done (And.intro Row143324.done (And.intro Row143325.done (And.intro Row143326.done (Row143327.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143328.done (And.intro Row143329.done (And.intro Row143330.done (And.intro Row143331.done (And.intro Row143332.done (And.intro Row143333.done (And.intro Row143334.done (And.intro Row143335.done (And.intro Row143336.done (Row143337.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143338.done (And.intro Row143339.done (And.intro Row143340.done (And.intro Row143341.done (And.intro Row143342.done (And.intro Row143343.done (And.intro Row143344.done (And.intro Row143345.done (And.intro Row143346.done (Row143347.done)))))))))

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
end Elkies28.ScalarShards.G097
