import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z009
import roots.K28Z010

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G096
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem285 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C285.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem286 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C286.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem287 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C287.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N035.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h)))))))))))))

private lemma mem288 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C288.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N004.rawData,
    Elkies28.K28T00N036.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))

namespace Row143148
local instance : Fact (Nat.Prime 709927) := ⟨Elkies28.K28Z009.datum680.prime⟩
noncomputable def split : SplitData 709927 where
  t0 := Elkies28.K28Z009.datum680.translatedRoot
  t1 := Elkies28.K28Z009.datum681.translatedRoot
  t2 := Elkies28.K28Z009.datum682.translatedRoot
  exponent := Elkies28.K28Z009.datum680.exponent
  root0 := Elkies28.K28Z009.datum680.root
  root1 := Elkies28.K28Z009.datum681.root
  root2 := Elkies28.K28Z009.datum682.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143148)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57097, by decide⟩ ⟨57098, by decide⟩ ⟨57099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143148) = [(57097, 2), (57098, 2), (57099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum680 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum681 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum682 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum680 (mem285 Elkies28.K28Z009.datum680 hm0) ⟨57097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum681 (mem285 Elkies28.K28Z009.datum681 hm1) ⟨57098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum682 (mem285 Elkies28.K28Z009.datum682 hm2) ⟨57099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143148

namespace Row143149
local instance : Fact (Nat.Prime 710009) := ⟨Elkies28.K28Z009.datum685.prime⟩
noncomputable def split : SplitData 710009 where
  t0 := Elkies28.K28Z009.datum685.translatedRoot
  t1 := Elkies28.K28Z009.datum686.translatedRoot
  t2 := Elkies28.K28Z009.datum687.translatedRoot
  exponent := Elkies28.K28Z009.datum685.exponent
  root0 := Elkies28.K28Z009.datum685.root
  root1 := Elkies28.K28Z009.datum686.root
  root2 := Elkies28.K28Z009.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143149)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57102, by decide⟩ ⟨57103, by decide⟩ ⟨57104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143149) = [(57102, 2), (57103, 2), (57104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum685 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum686 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum687 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum685 (mem285 Elkies28.K28Z009.datum685 hm0) ⟨57102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum686 (mem285 Elkies28.K28Z009.datum686 hm1) ⟨57103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum687 (mem285 Elkies28.K28Z009.datum687 hm2) ⟨57104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143149

namespace Row143150
local instance : Fact (Nat.Prime 710081) := ⟨Elkies28.K28Z009.datum692.prime⟩
noncomputable def split : SplitData 710081 where
  t0 := Elkies28.K28Z009.datum692.translatedRoot
  t1 := Elkies28.K28Z009.datum693.translatedRoot
  t2 := Elkies28.K28Z009.datum694.translatedRoot
  exponent := Elkies28.K28Z009.datum692.exponent
  root0 := Elkies28.K28Z009.datum692.root
  root1 := Elkies28.K28Z009.datum693.root
  root2 := Elkies28.K28Z009.datum694.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143150)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57109, by decide⟩ ⟨57110, by decide⟩ ⟨57111, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143150) = [(57109, 2), (57110, 2), (57111, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum692 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum693 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum694 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum692 (mem285 Elkies28.K28Z009.datum692 hm0) ⟨57109, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum693 (mem285 Elkies28.K28Z009.datum693 hm1) ⟨57110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum694 (mem285 Elkies28.K28Z009.datum694 hm2) ⟨57111, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143150

namespace Row143151
local instance : Fact (Nat.Prime 710219) := ⟨Elkies28.K28Z009.datum696.prime⟩
noncomputable def split : SplitData 710219 where
  t0 := Elkies28.K28Z009.datum696.translatedRoot
  t1 := Elkies28.K28Z009.datum697.translatedRoot
  t2 := Elkies28.K28Z009.datum698.translatedRoot
  exponent := Elkies28.K28Z009.datum696.exponent
  root0 := Elkies28.K28Z009.datum696.root
  root1 := Elkies28.K28Z009.datum697.root
  root2 := Elkies28.K28Z009.datum698.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143151)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57113, by decide⟩ ⟨57114, by decide⟩ ⟨57115, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143151) = [(57113, 2), (57114, 2), (57115, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum696 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum697 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum698 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum696 (mem285 Elkies28.K28Z009.datum696 hm0) ⟨57113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum697 (mem285 Elkies28.K28Z009.datum697 hm1) ⟨57114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum698 (mem285 Elkies28.K28Z009.datum698 hm2) ⟨57115, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143151

namespace Row143152
local instance : Fact (Nat.Prime 710257) := ⟨Elkies28.K28Z009.datum700.prime⟩
noncomputable def split : SplitData 710257 where
  t0 := Elkies28.K28Z009.datum700.translatedRoot
  t1 := Elkies28.K28Z009.datum701.translatedRoot
  t2 := Elkies28.K28Z009.datum702.translatedRoot
  exponent := Elkies28.K28Z009.datum700.exponent
  root0 := Elkies28.K28Z009.datum700.root
  root1 := Elkies28.K28Z009.datum701.root
  root2 := Elkies28.K28Z009.datum702.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143152)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57117, by decide⟩ ⟨57118, by decide⟩ ⟨57119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143152) = [(57117, 2), (57118, 2), (57119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum700 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum701 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum702 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum700 (mem285 Elkies28.K28Z009.datum700 hm0) ⟨57117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum701 (mem285 Elkies28.K28Z009.datum701 hm1) ⟨57118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum702 (mem285 Elkies28.K28Z009.datum702 hm2) ⟨57119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143152

namespace Row143153
local instance : Fact (Nat.Prime 710299) := ⟨Elkies28.K28Z009.datum705.prime⟩
noncomputable def split : SplitData 710299 where
  t0 := Elkies28.K28Z009.datum705.translatedRoot
  t1 := Elkies28.K28Z009.datum706.translatedRoot
  t2 := Elkies28.K28Z009.datum707.translatedRoot
  exponent := Elkies28.K28Z009.datum705.exponent
  root0 := Elkies28.K28Z009.datum705.root
  root1 := Elkies28.K28Z009.datum706.root
  root2 := Elkies28.K28Z009.datum707.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143153)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57122, by decide⟩ ⟨57123, by decide⟩ ⟨57124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143153) = [(57122, 2), (57123, 2), (57124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum705 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum706 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum707 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum705 (mem285 Elkies28.K28Z009.datum705 hm0) ⟨57122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum706 (mem285 Elkies28.K28Z009.datum706 hm1) ⟨57123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum707 (mem285 Elkies28.K28Z009.datum707 hm2) ⟨57124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143153

namespace Row143154
local instance : Fact (Nat.Prime 710371) := ⟨Elkies28.K28Z009.datum710.prime⟩
noncomputable def split : SplitData 710371 where
  t0 := Elkies28.K28Z009.datum710.translatedRoot
  t1 := Elkies28.K28Z009.datum711.translatedRoot
  t2 := Elkies28.K28Z009.datum712.translatedRoot
  exponent := Elkies28.K28Z009.datum710.exponent
  root0 := Elkies28.K28Z009.datum710.root
  root1 := Elkies28.K28Z009.datum711.root
  root2 := Elkies28.K28Z009.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143154)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57127, by decide⟩ ⟨57128, by decide⟩ ⟨57129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143154) = [(57127, 2), (57128, 2), (57129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum710 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum711 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum712 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum710 (mem285 Elkies28.K28Z009.datum710 hm0) ⟨57127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum711 (mem285 Elkies28.K28Z009.datum711 hm1) ⟨57128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum712 (mem285 Elkies28.K28Z009.datum712 hm2) ⟨57129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143154

namespace Row143155
local instance : Fact (Nat.Prime 710443) := ⟨Elkies28.K28Z009.datum716.prime⟩
noncomputable def split : SplitData 710443 where
  t0 := Elkies28.K28Z009.datum716.translatedRoot
  t1 := Elkies28.K28Z009.datum717.translatedRoot
  t2 := Elkies28.K28Z009.datum718.translatedRoot
  exponent := Elkies28.K28Z009.datum716.exponent
  root0 := Elkies28.K28Z009.datum716.root
  root1 := Elkies28.K28Z009.datum717.root
  root2 := Elkies28.K28Z009.datum718.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143155)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57133, by decide⟩ ⟨57134, by decide⟩ ⟨57135, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143155) = [(57133, 2), (57134, 2), (57135, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum716 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum717 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum718 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum716 (mem285 Elkies28.K28Z009.datum716 hm0) ⟨57133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum717 (mem285 Elkies28.K28Z009.datum717 hm1) ⟨57134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum718 (mem285 Elkies28.K28Z009.datum718 hm2) ⟨57135, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143155

namespace Row143156
local instance : Fact (Nat.Prime 710483) := ⟨Elkies28.K28Z009.datum722.prime⟩
noncomputable def split : SplitData 710483 where
  t0 := Elkies28.K28Z009.datum722.translatedRoot
  t1 := Elkies28.K28Z009.datum723.translatedRoot
  t2 := Elkies28.K28Z009.datum724.translatedRoot
  exponent := Elkies28.K28Z009.datum722.exponent
  root0 := Elkies28.K28Z009.datum722.root
  root1 := Elkies28.K28Z009.datum723.root
  root2 := Elkies28.K28Z009.datum724.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143156)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57139, by decide⟩ ⟨57140, by decide⟩ ⟨57141, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143156) = [(57139, 2), (57140, 2), (57141, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum722 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum723 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum724 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum722 (mem285 Elkies28.K28Z009.datum722 hm0) ⟨57139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum723 (mem285 Elkies28.K28Z009.datum723 hm1) ⟨57140, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum724 (mem285 Elkies28.K28Z009.datum724 hm2) ⟨57141, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143156

namespace Row143157
local instance : Fact (Nat.Prime 710513) := ⟨Elkies28.K28Z009.datum725.prime⟩
noncomputable def split : SplitData 710513 where
  t0 := Elkies28.K28Z009.datum725.translatedRoot
  t1 := Elkies28.K28Z009.datum726.translatedRoot
  t2 := Elkies28.K28Z009.datum727.translatedRoot
  exponent := Elkies28.K28Z009.datum725.exponent
  root0 := Elkies28.K28Z009.datum725.root
  root1 := Elkies28.K28Z009.datum726.root
  root2 := Elkies28.K28Z009.datum727.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143157)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57142, by decide⟩ ⟨57143, by decide⟩ ⟨57144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143157) = [(57142, 2), (57143, 2), (57144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum725 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum726 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum727 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum725 (mem285 Elkies28.K28Z009.datum725 hm0) ⟨57142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum726 (mem285 Elkies28.K28Z009.datum726 hm1) ⟨57143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum727 (mem285 Elkies28.K28Z009.datum727 hm2) ⟨57144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143157

namespace Row143158
local instance : Fact (Nat.Prime 710693) := ⟨Elkies28.K28Z009.datum737.prime⟩
noncomputable def split : SplitData 710693 where
  t0 := Elkies28.K28Z009.datum737.translatedRoot
  t1 := Elkies28.K28Z009.datum738.translatedRoot
  t2 := Elkies28.K28Z009.datum739.translatedRoot
  exponent := Elkies28.K28Z009.datum737.exponent
  root0 := Elkies28.K28Z009.datum737.root
  root1 := Elkies28.K28Z009.datum738.root
  root2 := Elkies28.K28Z009.datum739.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143158)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57154, by decide⟩ ⟨57155, by decide⟩ ⟨57156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143158) = [(57154, 2), (57155, 2), (57156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum737 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum738 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum739 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum737 (mem285 Elkies28.K28Z009.datum737 hm0) ⟨57154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum738 (mem285 Elkies28.K28Z009.datum738 hm1) ⟨57155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum739 (mem285 Elkies28.K28Z009.datum739 hm2) ⟨57156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143158

namespace Row143159
local instance : Fact (Nat.Prime 711001) := ⟨Elkies28.K28Z009.datum753.prime⟩
noncomputable def split : SplitData 711001 where
  t0 := Elkies28.K28Z009.datum753.translatedRoot
  t1 := Elkies28.K28Z009.datum754.translatedRoot
  t2 := Elkies28.K28Z009.datum755.translatedRoot
  exponent := Elkies28.K28Z009.datum753.exponent
  root0 := Elkies28.K28Z009.datum753.root
  root1 := Elkies28.K28Z009.datum754.root
  root2 := Elkies28.K28Z009.datum755.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143159)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57170, by decide⟩ ⟨57171, by decide⟩ ⟨57172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143159) = [(57170, 2), (57171, 2), (57172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum753 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum754 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum755 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum753 (mem285 Elkies28.K28Z009.datum753 hm0) ⟨57170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum754 (mem285 Elkies28.K28Z009.datum754 hm1) ⟨57171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum755 (mem285 Elkies28.K28Z009.datum755 hm2) ⟨57172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143159

namespace Row143160
local instance : Fact (Nat.Prime 711287) := ⟨Elkies28.K28Z009.datum767.prime⟩
noncomputable def split : SplitData 711287 where
  t0 := Elkies28.K28Z009.datum767.translatedRoot
  t1 := Elkies28.K28Z009.datum768.translatedRoot
  t2 := Elkies28.K28Z009.datum769.translatedRoot
  exponent := Elkies28.K28Z009.datum767.exponent
  root0 := Elkies28.K28Z009.datum767.root
  root1 := Elkies28.K28Z009.datum768.root
  root2 := Elkies28.K28Z009.datum769.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143160)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57184, by decide⟩ ⟨57185, by decide⟩ ⟨57186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143160) = [(57184, 2), (57185, 2), (57186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum767 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum768 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum769 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum767 (mem285 Elkies28.K28Z009.datum767 hm0) ⟨57184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum768 (mem285 Elkies28.K28Z009.datum768 hm1) ⟨57185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum769 (mem285 Elkies28.K28Z009.datum769 hm2) ⟨57186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143160

namespace Row143161
local instance : Fact (Nat.Prime 711437) := ⟨Elkies28.K28Z009.datum777.prime⟩
noncomputable def split : SplitData 711437 where
  t0 := Elkies28.K28Z009.datum777.translatedRoot
  t1 := Elkies28.K28Z009.datum778.translatedRoot
  t2 := Elkies28.K28Z009.datum779.translatedRoot
  exponent := Elkies28.K28Z009.datum777.exponent
  root0 := Elkies28.K28Z009.datum777.root
  root1 := Elkies28.K28Z009.datum778.root
  root2 := Elkies28.K28Z009.datum779.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143161)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57194, by decide⟩ ⟨57195, by decide⟩ ⟨57196, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143161) = [(57194, 2), (57195, 2), (57196, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum777 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum778 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum779 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum777 (mem285 Elkies28.K28Z009.datum777 hm0) ⟨57194, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum778 (mem285 Elkies28.K28Z009.datum778 hm1) ⟨57195, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum779 (mem285 Elkies28.K28Z009.datum779 hm2) ⟨57196, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143161

namespace Row143162
local instance : Fact (Nat.Prime 711497) := ⟨Elkies28.K28Z009.datum781.prime⟩
noncomputable def split : SplitData 711497 where
  t0 := Elkies28.K28Z009.datum781.translatedRoot
  t1 := Elkies28.K28Z009.datum782.translatedRoot
  t2 := Elkies28.K28Z009.datum783.translatedRoot
  exponent := Elkies28.K28Z009.datum781.exponent
  root0 := Elkies28.K28Z009.datum781.root
  root1 := Elkies28.K28Z009.datum782.root
  root2 := Elkies28.K28Z009.datum783.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143162)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57198, by decide⟩ ⟨57199, by decide⟩ ⟨57200, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143162) = [(57198, 2), (57199, 2), (57200, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum781 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum782 ∈ Elkies28.K28C285.rawData := by simp [Elkies28.K28C285.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum783 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum781 (mem285 Elkies28.K28Z009.datum781 hm0) ⟨57198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum782 (mem285 Elkies28.K28Z009.datum782 hm1) ⟨57199, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum783 (mem286 Elkies28.K28Z009.datum783 hm2) ⟨57200, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143162

namespace Row143163
local instance : Fact (Nat.Prime 711523) := ⟨Elkies28.K28Z009.datum785.prime⟩
noncomputable def split : SplitData 711523 where
  t0 := Elkies28.K28Z009.datum785.translatedRoot
  t1 := Elkies28.K28Z009.datum786.translatedRoot
  t2 := Elkies28.K28Z009.datum787.translatedRoot
  exponent := Elkies28.K28Z009.datum785.exponent
  root0 := Elkies28.K28Z009.datum785.root
  root1 := Elkies28.K28Z009.datum786.root
  root2 := Elkies28.K28Z009.datum787.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143163)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57202, by decide⟩ ⟨57203, by decide⟩ ⟨57204, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143163) = [(57202, 2), (57203, 2), (57204, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum785 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum786 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum787 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum785 (mem286 Elkies28.K28Z009.datum785 hm0) ⟨57202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum786 (mem286 Elkies28.K28Z009.datum786 hm1) ⟨57203, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum787 (mem286 Elkies28.K28Z009.datum787 hm2) ⟨57204, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143163

namespace Row143164
local instance : Fact (Nat.Prime 711539) := ⟨Elkies28.K28Z009.datum788.prime⟩
noncomputable def split : SplitData 711539 where
  t0 := Elkies28.K28Z009.datum788.translatedRoot
  t1 := Elkies28.K28Z009.datum789.translatedRoot
  t2 := Elkies28.K28Z009.datum790.translatedRoot
  exponent := Elkies28.K28Z009.datum788.exponent
  root0 := Elkies28.K28Z009.datum788.root
  root1 := Elkies28.K28Z009.datum789.root
  root2 := Elkies28.K28Z009.datum790.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143164)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57205, by decide⟩ ⟨57206, by decide⟩ ⟨57207, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143164) = [(57205, 2), (57206, 2), (57207, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum788 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum789 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum790 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum788 (mem286 Elkies28.K28Z009.datum788 hm0) ⟨57205, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum789 (mem286 Elkies28.K28Z009.datum789 hm1) ⟨57206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum790 (mem286 Elkies28.K28Z009.datum790 hm2) ⟨57207, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143164

namespace Row143165
local instance : Fact (Nat.Prime 711583) := ⟨Elkies28.K28Z009.datum791.prime⟩
noncomputable def split : SplitData 711583 where
  t0 := Elkies28.K28Z009.datum791.translatedRoot
  t1 := Elkies28.K28Z009.datum792.translatedRoot
  t2 := Elkies28.K28Z009.datum793.translatedRoot
  exponent := Elkies28.K28Z009.datum791.exponent
  root0 := Elkies28.K28Z009.datum791.root
  root1 := Elkies28.K28Z009.datum792.root
  root2 := Elkies28.K28Z009.datum793.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143165)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57208, by decide⟩ ⟨57209, by decide⟩ ⟨57210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143165) = [(57208, 2), (57209, 2), (57210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum791 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum792 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum793 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum791 (mem286 Elkies28.K28Z009.datum791 hm0) ⟨57208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum792 (mem286 Elkies28.K28Z009.datum792 hm1) ⟨57209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum793 (mem286 Elkies28.K28Z009.datum793 hm2) ⟨57210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143165

namespace Row143166
local instance : Fact (Nat.Prime 711649) := ⟨Elkies28.K28Z009.datum797.prime⟩
noncomputable def split : SplitData 711649 where
  t0 := Elkies28.K28Z009.datum797.translatedRoot
  t1 := Elkies28.K28Z009.datum798.translatedRoot
  t2 := Elkies28.K28Z009.datum799.translatedRoot
  exponent := Elkies28.K28Z009.datum797.exponent
  root0 := Elkies28.K28Z009.datum797.root
  root1 := Elkies28.K28Z009.datum798.root
  root2 := Elkies28.K28Z009.datum799.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143166)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57214, by decide⟩ ⟨57215, by decide⟩ ⟨57216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143166) = [(57214, 2), (57215, 2), (57216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum797 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum798 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum799 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum797 (mem286 Elkies28.K28Z009.datum797 hm0) ⟨57214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum798 (mem286 Elkies28.K28Z009.datum798 hm1) ⟨57215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum799 (mem286 Elkies28.K28Z009.datum799 hm2) ⟨57216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143166

namespace Row143167
local instance : Fact (Nat.Prime 711707) := ⟨Elkies28.K28Z009.datum803.prime⟩
noncomputable def split : SplitData 711707 where
  t0 := Elkies28.K28Z009.datum803.translatedRoot
  t1 := Elkies28.K28Z009.datum804.translatedRoot
  t2 := Elkies28.K28Z009.datum805.translatedRoot
  exponent := Elkies28.K28Z009.datum803.exponent
  root0 := Elkies28.K28Z009.datum803.root
  root1 := Elkies28.K28Z009.datum804.root
  root2 := Elkies28.K28Z009.datum805.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143167)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57220, by decide⟩ ⟨57221, by decide⟩ ⟨57222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143167) = [(57220, 2), (57221, 2), (57222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum803 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum804 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum805 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum803 (mem286 Elkies28.K28Z009.datum803 hm0) ⟨57220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum804 (mem286 Elkies28.K28Z009.datum804 hm1) ⟨57221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum805 (mem286 Elkies28.K28Z009.datum805 hm2) ⟨57222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143167

namespace Row143168
local instance : Fact (Nat.Prime 711709) := ⟨Elkies28.K28Z009.datum806.prime⟩
noncomputable def split : SplitData 711709 where
  t0 := Elkies28.K28Z009.datum806.translatedRoot
  t1 := Elkies28.K28Z009.datum807.translatedRoot
  t2 := Elkies28.K28Z009.datum808.translatedRoot
  exponent := Elkies28.K28Z009.datum806.exponent
  root0 := Elkies28.K28Z009.datum806.root
  root1 := Elkies28.K28Z009.datum807.root
  root2 := Elkies28.K28Z009.datum808.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143168)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57223, by decide⟩ ⟨57224, by decide⟩ ⟨57225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143168) = [(57223, 2), (57224, 2), (57225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum806 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum807 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum808 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum806 (mem286 Elkies28.K28Z009.datum806 hm0) ⟨57223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum807 (mem286 Elkies28.K28Z009.datum807 hm1) ⟨57224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum808 (mem286 Elkies28.K28Z009.datum808 hm2) ⟨57225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143168

namespace Row143169
local instance : Fact (Nat.Prime 711731) := ⟨Elkies28.K28Z009.datum810.prime⟩
noncomputable def split : SplitData 711731 where
  t0 := Elkies28.K28Z009.datum810.translatedRoot
  t1 := Elkies28.K28Z009.datum811.translatedRoot
  t2 := Elkies28.K28Z009.datum812.translatedRoot
  exponent := Elkies28.K28Z009.datum810.exponent
  root0 := Elkies28.K28Z009.datum810.root
  root1 := Elkies28.K28Z009.datum811.root
  root2 := Elkies28.K28Z009.datum812.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143169)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57227, by decide⟩ ⟨57228, by decide⟩ ⟨57229, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143169) = [(57227, 2), (57228, 2), (57229, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum810 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum811 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum812 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum810 (mem286 Elkies28.K28Z009.datum810 hm0) ⟨57227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum811 (mem286 Elkies28.K28Z009.datum811 hm1) ⟨57228, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum812 (mem286 Elkies28.K28Z009.datum812 hm2) ⟨57229, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143169

namespace Row143170
local instance : Fact (Nat.Prime 711877) := ⟨Elkies28.K28Z009.datum821.prime⟩
noncomputable def split : SplitData 711877 where
  t0 := Elkies28.K28Z009.datum821.translatedRoot
  t1 := Elkies28.K28Z009.datum822.translatedRoot
  t2 := Elkies28.K28Z009.datum823.translatedRoot
  exponent := Elkies28.K28Z009.datum821.exponent
  root0 := Elkies28.K28Z009.datum821.root
  root1 := Elkies28.K28Z009.datum822.root
  root2 := Elkies28.K28Z009.datum823.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143170)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57238, by decide⟩ ⟨57239, by decide⟩ ⟨57240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143170) = [(57238, 2), (57239, 2), (57240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum821 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum822 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum823 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum821 (mem286 Elkies28.K28Z009.datum821 hm0) ⟨57238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum822 (mem286 Elkies28.K28Z009.datum822 hm1) ⟨57239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum823 (mem286 Elkies28.K28Z009.datum823 hm2) ⟨57240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143170

namespace Row143171
local instance : Fact (Nat.Prime 711929) := ⟨Elkies28.K28Z009.datum825.prime⟩
noncomputable def split : SplitData 711929 where
  t0 := Elkies28.K28Z009.datum825.translatedRoot
  t1 := Elkies28.K28Z009.datum826.translatedRoot
  t2 := Elkies28.K28Z009.datum827.translatedRoot
  exponent := Elkies28.K28Z009.datum825.exponent
  root0 := Elkies28.K28Z009.datum825.root
  root1 := Elkies28.K28Z009.datum826.root
  root2 := Elkies28.K28Z009.datum827.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143171)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57242, by decide⟩ ⟨57243, by decide⟩ ⟨57244, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143171) = [(57242, 2), (57243, 2), (57244, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum825 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum826 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum827 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum825 (mem286 Elkies28.K28Z009.datum825 hm0) ⟨57242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum826 (mem286 Elkies28.K28Z009.datum826 hm1) ⟨57243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum827 (mem286 Elkies28.K28Z009.datum827 hm2) ⟨57244, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143171

namespace Row143172
local instance : Fact (Nat.Prime 711967) := ⟨Elkies28.K28Z009.datum828.prime⟩
noncomputable def split : SplitData 711967 where
  t0 := Elkies28.K28Z009.datum828.translatedRoot
  t1 := Elkies28.K28Z009.datum829.translatedRoot
  t2 := Elkies28.K28Z009.datum830.translatedRoot
  exponent := Elkies28.K28Z009.datum828.exponent
  root0 := Elkies28.K28Z009.datum828.root
  root1 := Elkies28.K28Z009.datum829.root
  root2 := Elkies28.K28Z009.datum830.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143172)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57245, by decide⟩ ⟨57246, by decide⟩ ⟨57247, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143172) = [(57245, 2), (57246, 2), (57247, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum828 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum829 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum830 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum828 (mem286 Elkies28.K28Z009.datum828 hm0) ⟨57245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum829 (mem286 Elkies28.K28Z009.datum829 hm1) ⟨57246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum830 (mem286 Elkies28.K28Z009.datum830 hm2) ⟨57247, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143172

namespace Row143173
local instance : Fact (Nat.Prime 712067) := ⟨Elkies28.K28Z009.datum834.prime⟩
noncomputable def split : SplitData 712067 where
  t0 := Elkies28.K28Z009.datum834.translatedRoot
  t1 := Elkies28.K28Z009.datum835.translatedRoot
  t2 := Elkies28.K28Z009.datum836.translatedRoot
  exponent := Elkies28.K28Z009.datum834.exponent
  root0 := Elkies28.K28Z009.datum834.root
  root1 := Elkies28.K28Z009.datum835.root
  root2 := Elkies28.K28Z009.datum836.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143173)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57251, by decide⟩ ⟨57252, by decide⟩ ⟨57253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143173) = [(57251, 2), (57252, 2), (57253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum834 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum835 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum836 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum834 (mem286 Elkies28.K28Z009.datum834 hm0) ⟨57251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum835 (mem286 Elkies28.K28Z009.datum835 hm1) ⟨57252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum836 (mem286 Elkies28.K28Z009.datum836 hm2) ⟨57253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143173

namespace Row143174
local instance : Fact (Nat.Prime 712093) := ⟨Elkies28.K28Z009.datum837.prime⟩
noncomputable def split : SplitData 712093 where
  t0 := Elkies28.K28Z009.datum837.translatedRoot
  t1 := Elkies28.K28Z009.datum838.translatedRoot
  t2 := Elkies28.K28Z009.datum839.translatedRoot
  exponent := Elkies28.K28Z009.datum837.exponent
  root0 := Elkies28.K28Z009.datum837.root
  root1 := Elkies28.K28Z009.datum838.root
  root2 := Elkies28.K28Z009.datum839.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143174)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57254, by decide⟩ ⟨57255, by decide⟩ ⟨57256, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143174) = [(57254, 2), (57255, 2), (57256, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum837 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum838 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum839 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum837 (mem286 Elkies28.K28Z009.datum837 hm0) ⟨57254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum838 (mem286 Elkies28.K28Z009.datum838 hm1) ⟨57255, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum839 (mem286 Elkies28.K28Z009.datum839 hm2) ⟨57256, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143174

namespace Row143175
local instance : Fact (Nat.Prime 712109) := ⟨Elkies28.K28Z009.datum840.prime⟩
noncomputable def split : SplitData 712109 where
  t0 := Elkies28.K28Z009.datum840.translatedRoot
  t1 := Elkies28.K28Z009.datum841.translatedRoot
  t2 := Elkies28.K28Z009.datum842.translatedRoot
  exponent := Elkies28.K28Z009.datum840.exponent
  root0 := Elkies28.K28Z009.datum840.root
  root1 := Elkies28.K28Z009.datum841.root
  root2 := Elkies28.K28Z009.datum842.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143175)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57257, by decide⟩ ⟨57258, by decide⟩ ⟨57259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143175) = [(57257, 2), (57258, 2), (57259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum840 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum841 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum842 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum840 (mem286 Elkies28.K28Z009.datum840 hm0) ⟨57257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum841 (mem286 Elkies28.K28Z009.datum841 hm1) ⟨57258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum842 (mem286 Elkies28.K28Z009.datum842 hm2) ⟨57259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143175

namespace Row143176
local instance : Fact (Nat.Prime 712219) := ⟨Elkies28.K28Z009.datum848.prime⟩
noncomputable def split : SplitData 712219 where
  t0 := Elkies28.K28Z009.datum848.translatedRoot
  t1 := Elkies28.K28Z009.datum849.translatedRoot
  t2 := Elkies28.K28Z009.datum850.translatedRoot
  exponent := Elkies28.K28Z009.datum848.exponent
  root0 := Elkies28.K28Z009.datum848.root
  root1 := Elkies28.K28Z009.datum849.root
  root2 := Elkies28.K28Z009.datum850.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143176)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57265, by decide⟩ ⟨57266, by decide⟩ ⟨57267, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143176) = [(57265, 2), (57266, 2), (57267, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum848 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum849 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum850 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum848 (mem286 Elkies28.K28Z009.datum848 hm0) ⟨57265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum849 (mem286 Elkies28.K28Z009.datum849 hm1) ⟨57266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum850 (mem286 Elkies28.K28Z009.datum850 hm2) ⟨57267, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143176

namespace Row143177
local instance : Fact (Nat.Prime 712331) := ⟨Elkies28.K28Z009.datum856.prime⟩
noncomputable def split : SplitData 712331 where
  t0 := Elkies28.K28Z009.datum856.translatedRoot
  t1 := Elkies28.K28Z009.datum857.translatedRoot
  t2 := Elkies28.K28Z009.datum858.translatedRoot
  exponent := Elkies28.K28Z009.datum856.exponent
  root0 := Elkies28.K28Z009.datum856.root
  root1 := Elkies28.K28Z009.datum857.root
  root2 := Elkies28.K28Z009.datum858.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143177)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57273, by decide⟩ ⟨57274, by decide⟩ ⟨57275, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143177) = [(57273, 2), (57274, 2), (57275, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum856 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum857 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum858 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum856 (mem286 Elkies28.K28Z009.datum856 hm0) ⟨57273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum857 (mem286 Elkies28.K28Z009.datum857 hm1) ⟨57274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum858 (mem286 Elkies28.K28Z009.datum858 hm2) ⟨57275, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143177

namespace Row143178
local instance : Fact (Nat.Prime 712489) := ⟨Elkies28.K28Z009.datum866.prime⟩
noncomputable def split : SplitData 712489 where
  t0 := Elkies28.K28Z009.datum866.translatedRoot
  t1 := Elkies28.K28Z009.datum867.translatedRoot
  t2 := Elkies28.K28Z009.datum868.translatedRoot
  exponent := Elkies28.K28Z009.datum866.exponent
  root0 := Elkies28.K28Z009.datum866.root
  root1 := Elkies28.K28Z009.datum867.root
  root2 := Elkies28.K28Z009.datum868.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143178)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57283, by decide⟩ ⟨57284, by decide⟩ ⟨57285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143178) = [(57283, 2), (57284, 2), (57285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum866 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum867 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum868 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum866 (mem286 Elkies28.K28Z009.datum866 hm0) ⟨57283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum867 (mem286 Elkies28.K28Z009.datum867 hm1) ⟨57284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum868 (mem286 Elkies28.K28Z009.datum868 hm2) ⟨57285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143178

namespace Row143179
local instance : Fact (Nat.Prime 712511) := ⟨Elkies28.K28Z009.datum871.prime⟩
noncomputable def split : SplitData 712511 where
  t0 := Elkies28.K28Z009.datum871.translatedRoot
  t1 := Elkies28.K28Z009.datum872.translatedRoot
  t2 := Elkies28.K28Z009.datum873.translatedRoot
  exponent := Elkies28.K28Z009.datum871.exponent
  root0 := Elkies28.K28Z009.datum871.root
  root1 := Elkies28.K28Z009.datum872.root
  root2 := Elkies28.K28Z009.datum873.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143179)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57288, by decide⟩ ⟨57289, by decide⟩ ⟨57290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143179) = [(57288, 2), (57289, 2), (57290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum871 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum872 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum873 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum871 (mem286 Elkies28.K28Z009.datum871 hm0) ⟨57288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum872 (mem286 Elkies28.K28Z009.datum872 hm1) ⟨57289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum873 (mem286 Elkies28.K28Z009.datum873 hm2) ⟨57290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143179

namespace Row143180
local instance : Fact (Nat.Prime 712561) := ⟨Elkies28.K28Z009.datum874.prime⟩
noncomputable def split : SplitData 712561 where
  t0 := Elkies28.K28Z009.datum874.translatedRoot
  t1 := Elkies28.K28Z009.datum875.translatedRoot
  t2 := Elkies28.K28Z009.datum876.translatedRoot
  exponent := Elkies28.K28Z009.datum874.exponent
  root0 := Elkies28.K28Z009.datum874.root
  root1 := Elkies28.K28Z009.datum875.root
  root2 := Elkies28.K28Z009.datum876.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143180)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57291, by decide⟩ ⟨57292, by decide⟩ ⟨57293, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143180) = [(57291, 2), (57292, 2), (57293, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum874 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum875 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum876 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum874 (mem286 Elkies28.K28Z009.datum874 hm0) ⟨57291, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum875 (mem286 Elkies28.K28Z009.datum875 hm1) ⟨57292, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum876 (mem286 Elkies28.K28Z009.datum876 hm2) ⟨57293, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143180

namespace Row143181
local instance : Fact (Nat.Prime 712711) := ⟨Elkies28.K28Z009.datum885.prime⟩
noncomputable def split : SplitData 712711 where
  t0 := Elkies28.K28Z009.datum885.translatedRoot
  t1 := Elkies28.K28Z009.datum886.translatedRoot
  t2 := Elkies28.K28Z009.datum887.translatedRoot
  exponent := Elkies28.K28Z009.datum885.exponent
  root0 := Elkies28.K28Z009.datum885.root
  root1 := Elkies28.K28Z009.datum886.root
  root2 := Elkies28.K28Z009.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143181)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57302, by decide⟩ ⟨57303, by decide⟩ ⟨57304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143181) = [(57302, 2), (57303, 2), (57304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum885 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum886 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum887 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum885 (mem286 Elkies28.K28Z009.datum885 hm0) ⟨57302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum886 (mem286 Elkies28.K28Z009.datum886 hm1) ⟨57303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum887 (mem286 Elkies28.K28Z009.datum887 hm2) ⟨57304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143181

namespace Row143182
local instance : Fact (Nat.Prime 712781) := ⟨Elkies28.K28Z009.datum888.prime⟩
noncomputable def split : SplitData 712781 where
  t0 := Elkies28.K28Z009.datum888.translatedRoot
  t1 := Elkies28.K28Z009.datum889.translatedRoot
  t2 := Elkies28.K28Z009.datum890.translatedRoot
  exponent := Elkies28.K28Z009.datum888.exponent
  root0 := Elkies28.K28Z009.datum888.root
  root1 := Elkies28.K28Z009.datum889.root
  root2 := Elkies28.K28Z009.datum890.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143182)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57305, by decide⟩ ⟨57306, by decide⟩ ⟨57307, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143182) = [(57305, 2), (57306, 2), (57307, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum888 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum889 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum890 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum888 (mem286 Elkies28.K28Z009.datum888 hm0) ⟨57305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum889 (mem286 Elkies28.K28Z009.datum889 hm1) ⟨57306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum890 (mem286 Elkies28.K28Z009.datum890 hm2) ⟨57307, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143182

namespace Row143183
local instance : Fact (Nat.Prime 712883) := ⟨Elkies28.K28Z009.datum895.prime⟩
noncomputable def split : SplitData 712883 where
  t0 := Elkies28.K28Z009.datum895.translatedRoot
  t1 := Elkies28.K28Z009.datum896.translatedRoot
  t2 := Elkies28.K28Z009.datum897.translatedRoot
  exponent := Elkies28.K28Z009.datum895.exponent
  root0 := Elkies28.K28Z009.datum895.root
  root1 := Elkies28.K28Z009.datum896.root
  root2 := Elkies28.K28Z009.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143183)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57312, by decide⟩ ⟨57313, by decide⟩ ⟨57314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143183) = [(57312, 2), (57313, 2), (57314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum895 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum896 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum897 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum895 (mem286 Elkies28.K28Z009.datum895 hm0) ⟨57312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum896 (mem286 Elkies28.K28Z009.datum896 hm1) ⟨57313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum897 (mem286 Elkies28.K28Z009.datum897 hm2) ⟨57314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143183

namespace Row143184
local instance : Fact (Nat.Prime 712927) := ⟨Elkies28.K28Z009.datum901.prime⟩
noncomputable def split : SplitData 712927 where
  t0 := Elkies28.K28Z009.datum901.translatedRoot
  t1 := Elkies28.K28Z009.datum902.translatedRoot
  t2 := Elkies28.K28Z009.datum903.translatedRoot
  exponent := Elkies28.K28Z009.datum901.exponent
  root0 := Elkies28.K28Z009.datum901.root
  root1 := Elkies28.K28Z009.datum902.root
  root2 := Elkies28.K28Z009.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143184)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57318, by decide⟩ ⟨57319, by decide⟩ ⟨57320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143184) = [(57318, 2), (57319, 2), (57320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum901 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum902 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum903 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum901 (mem286 Elkies28.K28Z009.datum901 hm0) ⟨57318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum902 (mem286 Elkies28.K28Z009.datum902 hm1) ⟨57319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum903 (mem286 Elkies28.K28Z009.datum903 hm2) ⟨57320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143184

namespace Row143185
local instance : Fact (Nat.Prime 713117) := ⟨Elkies28.K28Z009.datum912.prime⟩
noncomputable def split : SplitData 713117 where
  t0 := Elkies28.K28Z009.datum912.translatedRoot
  t1 := Elkies28.K28Z009.datum913.translatedRoot
  t2 := Elkies28.K28Z009.datum914.translatedRoot
  exponent := Elkies28.K28Z009.datum912.exponent
  root0 := Elkies28.K28Z009.datum912.root
  root1 := Elkies28.K28Z009.datum913.root
  root2 := Elkies28.K28Z009.datum914.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143185)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57329, by decide⟩ ⟨57330, by decide⟩ ⟨57331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143185) = [(57329, 2), (57330, 2), (57331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum912 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum913 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum914 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum912 (mem286 Elkies28.K28Z009.datum912 hm0) ⟨57329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum913 (mem286 Elkies28.K28Z009.datum913 hm1) ⟨57330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum914 (mem286 Elkies28.K28Z009.datum914 hm2) ⟨57331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143185

namespace Row143186
local instance : Fact (Nat.Prime 713129) := ⟨Elkies28.K28Z009.datum915.prime⟩
noncomputable def split : SplitData 713129 where
  t0 := Elkies28.K28Z009.datum915.translatedRoot
  t1 := Elkies28.K28Z009.datum916.translatedRoot
  t2 := Elkies28.K28Z009.datum917.translatedRoot
  exponent := Elkies28.K28Z009.datum915.exponent
  root0 := Elkies28.K28Z009.datum915.root
  root1 := Elkies28.K28Z009.datum916.root
  root2 := Elkies28.K28Z009.datum917.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143186)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57332, by decide⟩ ⟨57333, by decide⟩ ⟨57334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143186) = [(57332, 2), (57333, 2), (57334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum915 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum916 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum917 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum915 (mem286 Elkies28.K28Z009.datum915 hm0) ⟨57332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum916 (mem286 Elkies28.K28Z009.datum916 hm1) ⟨57333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum917 (mem286 Elkies28.K28Z009.datum917 hm2) ⟨57334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143186

namespace Row143187
local instance : Fact (Nat.Prime 713147) := ⟨Elkies28.K28Z009.datum918.prime⟩
noncomputable def split : SplitData 713147 where
  t0 := Elkies28.K28Z009.datum918.translatedRoot
  t1 := Elkies28.K28Z009.datum919.translatedRoot
  t2 := Elkies28.K28Z009.datum920.translatedRoot
  exponent := Elkies28.K28Z009.datum918.exponent
  root0 := Elkies28.K28Z009.datum918.root
  root1 := Elkies28.K28Z009.datum919.root
  root2 := Elkies28.K28Z009.datum920.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143187)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57335, by decide⟩ ⟨57336, by decide⟩ ⟨57337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143187) = [(57335, 2), (57336, 2), (57337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum918 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum919 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum920 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum918 (mem286 Elkies28.K28Z009.datum918 hm0) ⟨57335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum919 (mem286 Elkies28.K28Z009.datum919 hm1) ⟨57336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum920 (mem286 Elkies28.K28Z009.datum920 hm2) ⟨57337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143187

namespace Row143188
local instance : Fact (Nat.Prime 713159) := ⟨Elkies28.K28Z009.datum921.prime⟩
noncomputable def split : SplitData 713159 where
  t0 := Elkies28.K28Z009.datum921.translatedRoot
  t1 := Elkies28.K28Z009.datum922.translatedRoot
  t2 := Elkies28.K28Z009.datum923.translatedRoot
  exponent := Elkies28.K28Z009.datum921.exponent
  root0 := Elkies28.K28Z009.datum921.root
  root1 := Elkies28.K28Z009.datum922.root
  root2 := Elkies28.K28Z009.datum923.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143188)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57338, by decide⟩ ⟨57339, by decide⟩ ⟨57340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143188) = [(57338, 2), (57339, 2), (57340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum921 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum922 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum923 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum921 (mem286 Elkies28.K28Z009.datum921 hm0) ⟨57338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum922 (mem286 Elkies28.K28Z009.datum922 hm1) ⟨57339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum923 (mem286 Elkies28.K28Z009.datum923 hm2) ⟨57340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143188

namespace Row143189
local instance : Fact (Nat.Prime 713239) := ⟨Elkies28.K28Z009.datum930.prime⟩
noncomputable def split : SplitData 713239 where
  t0 := Elkies28.K28Z009.datum930.translatedRoot
  t1 := Elkies28.K28Z009.datum931.translatedRoot
  t2 := Elkies28.K28Z009.datum932.translatedRoot
  exponent := Elkies28.K28Z009.datum930.exponent
  root0 := Elkies28.K28Z009.datum930.root
  root1 := Elkies28.K28Z009.datum931.root
  root2 := Elkies28.K28Z009.datum932.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143189)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57347, by decide⟩ ⟨57348, by decide⟩ ⟨57349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143189) = [(57347, 2), (57348, 2), (57349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum930 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum931 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum932 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum930 (mem286 Elkies28.K28Z009.datum930 hm0) ⟨57347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum931 (mem286 Elkies28.K28Z009.datum931 hm1) ⟨57348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum932 (mem286 Elkies28.K28Z009.datum932 hm2) ⟨57349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143189

namespace Row143190
local instance : Fact (Nat.Prime 713243) := ⟨Elkies28.K28Z009.datum933.prime⟩
noncomputable def split : SplitData 713243 where
  t0 := Elkies28.K28Z009.datum933.translatedRoot
  t1 := Elkies28.K28Z009.datum934.translatedRoot
  t2 := Elkies28.K28Z009.datum935.translatedRoot
  exponent := Elkies28.K28Z009.datum933.exponent
  root0 := Elkies28.K28Z009.datum933.root
  root1 := Elkies28.K28Z009.datum934.root
  root2 := Elkies28.K28Z009.datum935.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143190)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57350, by decide⟩ ⟨57351, by decide⟩ ⟨57352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143190) = [(57350, 2), (57351, 2), (57352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum933 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum934 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum935 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum933 (mem286 Elkies28.K28Z009.datum933 hm0) ⟨57350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum934 (mem286 Elkies28.K28Z009.datum934 hm1) ⟨57351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum935 (mem286 Elkies28.K28Z009.datum935 hm2) ⟨57352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143190

namespace Row143191
local instance : Fact (Nat.Prime 713281) := ⟨Elkies28.K28Z009.datum938.prime⟩
noncomputable def split : SplitData 713281 where
  t0 := Elkies28.K28Z009.datum938.translatedRoot
  t1 := Elkies28.K28Z009.datum939.translatedRoot
  t2 := Elkies28.K28Z009.datum940.translatedRoot
  exponent := Elkies28.K28Z009.datum938.exponent
  root0 := Elkies28.K28Z009.datum938.root
  root1 := Elkies28.K28Z009.datum939.root
  root2 := Elkies28.K28Z009.datum940.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143191)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57355, by decide⟩ ⟨57356, by decide⟩ ⟨57357, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143191) = [(57355, 2), (57356, 2), (57357, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum938 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum939 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum940 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum938 (mem286 Elkies28.K28Z009.datum938 hm0) ⟨57355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum939 (mem286 Elkies28.K28Z009.datum939 hm1) ⟨57356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum940 (mem286 Elkies28.K28Z009.datum940 hm2) ⟨57357, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143191

namespace Row143192
local instance : Fact (Nat.Prime 713351) := ⟨Elkies28.K28Z009.datum944.prime⟩
noncomputable def split : SplitData 713351 where
  t0 := Elkies28.K28Z009.datum944.translatedRoot
  t1 := Elkies28.K28Z009.datum945.translatedRoot
  t2 := Elkies28.K28Z009.datum946.translatedRoot
  exponent := Elkies28.K28Z009.datum944.exponent
  root0 := Elkies28.K28Z009.datum944.root
  root1 := Elkies28.K28Z009.datum945.root
  root2 := Elkies28.K28Z009.datum946.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143192)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57361, by decide⟩ ⟨57362, by decide⟩ ⟨57363, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143192) = [(57361, 2), (57362, 2), (57363, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum944 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum945 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum946 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum944 (mem286 Elkies28.K28Z009.datum944 hm0) ⟨57361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum945 (mem286 Elkies28.K28Z009.datum945 hm1) ⟨57362, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum946 (mem286 Elkies28.K28Z009.datum946 hm2) ⟨57363, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143192

namespace Row143193
local instance : Fact (Nat.Prime 713381) := ⟨Elkies28.K28Z009.datum949.prime⟩
noncomputable def split : SplitData 713381 where
  t0 := Elkies28.K28Z009.datum949.translatedRoot
  t1 := Elkies28.K28Z009.datum950.translatedRoot
  t2 := Elkies28.K28Z009.datum951.translatedRoot
  exponent := Elkies28.K28Z009.datum949.exponent
  root0 := Elkies28.K28Z009.datum949.root
  root1 := Elkies28.K28Z009.datum950.root
  root2 := Elkies28.K28Z009.datum951.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143193)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57366, by decide⟩ ⟨57367, by decide⟩ ⟨57368, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143193) = [(57366, 2), (57367, 2), (57368, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum949 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum950 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum951 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum949 (mem286 Elkies28.K28Z009.datum949 hm0) ⟨57366, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum950 (mem286 Elkies28.K28Z009.datum950 hm1) ⟨57367, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum951 (mem286 Elkies28.K28Z009.datum951 hm2) ⟨57368, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143193

namespace Row143194
local instance : Fact (Nat.Prime 713477) := ⟨Elkies28.K28Z009.datum954.prime⟩
noncomputable def split : SplitData 713477 where
  t0 := Elkies28.K28Z009.datum954.translatedRoot
  t1 := Elkies28.K28Z009.datum955.translatedRoot
  t2 := Elkies28.K28Z009.datum956.translatedRoot
  exponent := Elkies28.K28Z009.datum954.exponent
  root0 := Elkies28.K28Z009.datum954.root
  root1 := Elkies28.K28Z009.datum955.root
  root2 := Elkies28.K28Z009.datum956.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143194)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57371, by decide⟩ ⟨57372, by decide⟩ ⟨57373, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143194) = [(57371, 2), (57372, 2), (57373, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum954 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum955 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum956 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum954 (mem286 Elkies28.K28Z009.datum954 hm0) ⟨57371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum955 (mem286 Elkies28.K28Z009.datum955 hm1) ⟨57372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum956 (mem286 Elkies28.K28Z009.datum956 hm2) ⟨57373, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143194

namespace Row143195
local instance : Fact (Nat.Prime 713491) := ⟨Elkies28.K28Z009.datum957.prime⟩
noncomputable def split : SplitData 713491 where
  t0 := Elkies28.K28Z009.datum957.translatedRoot
  t1 := Elkies28.K28Z009.datum958.translatedRoot
  t2 := Elkies28.K28Z009.datum959.translatedRoot
  exponent := Elkies28.K28Z009.datum957.exponent
  root0 := Elkies28.K28Z009.datum957.root
  root1 := Elkies28.K28Z009.datum958.root
  root2 := Elkies28.K28Z009.datum959.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143195)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57374, by decide⟩ ⟨57375, by decide⟩ ⟨57376, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143195) = [(57374, 2), (57375, 2), (57376, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum957 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum958 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum959 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum957 (mem286 Elkies28.K28Z009.datum957 hm0) ⟨57374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum958 (mem286 Elkies28.K28Z009.datum958 hm1) ⟨57375, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum959 (mem286 Elkies28.K28Z009.datum959 hm2) ⟨57376, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143195

namespace Row143196
local instance : Fact (Nat.Prime 713501) := ⟨Elkies28.K28Z009.datum961.prime⟩
noncomputable def split : SplitData 713501 where
  t0 := Elkies28.K28Z009.datum961.translatedRoot
  t1 := Elkies28.K28Z009.datum962.translatedRoot
  t2 := Elkies28.K28Z009.datum963.translatedRoot
  exponent := Elkies28.K28Z009.datum961.exponent
  root0 := Elkies28.K28Z009.datum961.root
  root1 := Elkies28.K28Z009.datum962.root
  root2 := Elkies28.K28Z009.datum963.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143196)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57378, by decide⟩ ⟨57379, by decide⟩ ⟨57380, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143196) = [(57378, 2), (57379, 2), (57380, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum961 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum962 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum963 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum961 (mem286 Elkies28.K28Z009.datum961 hm0) ⟨57378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum962 (mem286 Elkies28.K28Z009.datum962 hm1) ⟨57379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum963 (mem286 Elkies28.K28Z009.datum963 hm2) ⟨57380, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143196

namespace Row143197
local instance : Fact (Nat.Prime 713569) := ⟨Elkies28.K28Z009.datum967.prime⟩
noncomputable def split : SplitData 713569 where
  t0 := Elkies28.K28Z009.datum967.translatedRoot
  t1 := Elkies28.K28Z009.datum968.translatedRoot
  t2 := Elkies28.K28Z009.datum969.translatedRoot
  exponent := Elkies28.K28Z009.datum967.exponent
  root0 := Elkies28.K28Z009.datum967.root
  root1 := Elkies28.K28Z009.datum968.root
  root2 := Elkies28.K28Z009.datum969.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143197)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57384, by decide⟩ ⟨57385, by decide⟩ ⟨57386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143197) = [(57384, 2), (57385, 2), (57386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum967 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum968 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum969 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum967 (mem286 Elkies28.K28Z009.datum967 hm0) ⟨57384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum968 (mem286 Elkies28.K28Z009.datum968 hm1) ⟨57385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum969 (mem286 Elkies28.K28Z009.datum969 hm2) ⟨57386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143197

namespace Row143198
local instance : Fact (Nat.Prime 713737) := ⟨Elkies28.K28Z009.datum975.prime⟩
noncomputable def split : SplitData 713737 where
  t0 := Elkies28.K28Z009.datum975.translatedRoot
  t1 := Elkies28.K28Z009.datum976.translatedRoot
  t2 := Elkies28.K28Z009.datum977.translatedRoot
  exponent := Elkies28.K28Z009.datum975.exponent
  root0 := Elkies28.K28Z009.datum975.root
  root1 := Elkies28.K28Z009.datum976.root
  root2 := Elkies28.K28Z009.datum977.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143198)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57392, by decide⟩ ⟨57393, by decide⟩ ⟨57394, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143198) = [(57392, 2), (57393, 2), (57394, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum975 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum976 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum977 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum975 (mem286 Elkies28.K28Z009.datum975 hm0) ⟨57392, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum976 (mem286 Elkies28.K28Z009.datum976 hm1) ⟨57393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum977 (mem286 Elkies28.K28Z009.datum977 hm2) ⟨57394, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143198

namespace Row143199
local instance : Fact (Nat.Prime 713747) := ⟨Elkies28.K28Z009.datum979.prime⟩
noncomputable def split : SplitData 713747 where
  t0 := Elkies28.K28Z009.datum979.translatedRoot
  t1 := Elkies28.K28Z009.datum980.translatedRoot
  t2 := Elkies28.K28Z009.datum981.translatedRoot
  exponent := Elkies28.K28Z009.datum979.exponent
  root0 := Elkies28.K28Z009.datum979.root
  root1 := Elkies28.K28Z009.datum980.root
  root2 := Elkies28.K28Z009.datum981.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143199)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57396, by decide⟩ ⟨57397, by decide⟩ ⟨57398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143199) = [(57396, 2), (57397, 2), (57398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum979 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum980 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum981 ∈ Elkies28.K28C286.rawData := by simp [Elkies28.K28C286.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum979 (mem286 Elkies28.K28Z009.datum979 hm0) ⟨57396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum980 (mem286 Elkies28.K28Z009.datum980 hm1) ⟨57397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum981 (mem286 Elkies28.K28Z009.datum981 hm2) ⟨57398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143199

namespace Row143200
local instance : Fact (Nat.Prime 713771) := ⟨Elkies28.K28Z009.datum983.prime⟩
noncomputable def split : SplitData 713771 where
  t0 := Elkies28.K28Z009.datum983.translatedRoot
  t1 := Elkies28.K28Z009.datum984.translatedRoot
  t2 := Elkies28.K28Z009.datum985.translatedRoot
  exponent := Elkies28.K28Z009.datum983.exponent
  root0 := Elkies28.K28Z009.datum983.root
  root1 := Elkies28.K28Z009.datum984.root
  root2 := Elkies28.K28Z009.datum985.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143200)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57400, by decide⟩ ⟨57401, by decide⟩ ⟨57402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143200) = [(57400, 2), (57401, 2), (57402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum983 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum984 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum985 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum983 (mem287 Elkies28.K28Z009.datum983 hm0) ⟨57400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum984 (mem287 Elkies28.K28Z009.datum984 hm1) ⟨57401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum985 (mem287 Elkies28.K28Z009.datum985 hm2) ⟨57402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143200

namespace Row143201
local instance : Fact (Nat.Prime 713827) := ⟨Elkies28.K28Z009.datum987.prime⟩
noncomputable def split : SplitData 713827 where
  t0 := Elkies28.K28Z009.datum987.translatedRoot
  t1 := Elkies28.K28Z009.datum988.translatedRoot
  t2 := Elkies28.K28Z009.datum989.translatedRoot
  exponent := Elkies28.K28Z009.datum987.exponent
  root0 := Elkies28.K28Z009.datum987.root
  root1 := Elkies28.K28Z009.datum988.root
  root2 := Elkies28.K28Z009.datum989.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143201)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57404, by decide⟩ ⟨57405, by decide⟩ ⟨57406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143201) = [(57404, 2), (57405, 2), (57406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum987 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum988 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum989 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum987 (mem287 Elkies28.K28Z009.datum987 hm0) ⟨57404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum988 (mem287 Elkies28.K28Z009.datum988 hm1) ⟨57405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum989 (mem287 Elkies28.K28Z009.datum989 hm2) ⟨57406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143201

namespace Row143202
local instance : Fact (Nat.Prime 713927) := ⟨Elkies28.K28Z009.datum995.prime⟩
noncomputable def split : SplitData 713927 where
  t0 := Elkies28.K28Z009.datum995.translatedRoot
  t1 := Elkies28.K28Z009.datum996.translatedRoot
  t2 := Elkies28.K28Z009.datum997.translatedRoot
  exponent := Elkies28.K28Z009.datum995.exponent
  root0 := Elkies28.K28Z009.datum995.root
  root1 := Elkies28.K28Z009.datum996.root
  root2 := Elkies28.K28Z009.datum997.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143202)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57412, by decide⟩ ⟨57413, by decide⟩ ⟨57414, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143202) = [(57412, 2), (57413, 2), (57414, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum995 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum996 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum997 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum995 (mem287 Elkies28.K28Z009.datum995 hm0) ⟨57412, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum996 (mem287 Elkies28.K28Z009.datum996 hm1) ⟨57413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum997 (mem287 Elkies28.K28Z009.datum997 hm2) ⟨57414, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143202

namespace Row143203
local instance : Fact (Nat.Prime 713941) := ⟨Elkies28.K28Z009.datum998.prime⟩
noncomputable def split : SplitData 713941 where
  t0 := Elkies28.K28Z009.datum998.translatedRoot
  t1 := Elkies28.K28Z009.datum999.translatedRoot
  t2 := Elkies28.K28Z010.datum000.translatedRoot
  exponent := Elkies28.K28Z009.datum998.exponent
  root0 := Elkies28.K28Z009.datum998.root
  root1 := Elkies28.K28Z009.datum999.root
  root2 := Elkies28.K28Z010.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143203)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57415, by decide⟩ ⟨57416, by decide⟩ ⟨57417, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143203) = [(57415, 2), (57416, 2), (57417, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum998 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z009.datum999 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum000 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z009.datum998 (mem287 Elkies28.K28Z009.datum998 hm0) ⟨57415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z009.datum999 (mem287 Elkies28.K28Z009.datum999 hm1) ⟨57416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum000 (mem287 Elkies28.K28Z010.datum000 hm2) ⟨57417, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143203

namespace Row143204
local instance : Fact (Nat.Prime 713957) := ⟨Elkies28.K28Z010.datum001.prime⟩
noncomputable def split : SplitData 713957 where
  t0 := Elkies28.K28Z010.datum001.translatedRoot
  t1 := Elkies28.K28Z010.datum002.translatedRoot
  t2 := Elkies28.K28Z010.datum003.translatedRoot
  exponent := Elkies28.K28Z010.datum001.exponent
  root0 := Elkies28.K28Z010.datum001.root
  root1 := Elkies28.K28Z010.datum002.root
  root2 := Elkies28.K28Z010.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143204)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57418, by decide⟩ ⟨57419, by decide⟩ ⟨57420, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143204) = [(57418, 2), (57419, 2), (57420, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum001 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum002 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum003 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum001 (mem287 Elkies28.K28Z010.datum001 hm0) ⟨57418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum002 (mem287 Elkies28.K28Z010.datum002 hm1) ⟨57419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum003 (mem287 Elkies28.K28Z010.datum003 hm2) ⟨57420, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143204

namespace Row143205
local instance : Fact (Nat.Prime 713981) := ⟨Elkies28.K28Z010.datum004.prime⟩
noncomputable def split : SplitData 713981 where
  t0 := Elkies28.K28Z010.datum004.translatedRoot
  t1 := Elkies28.K28Z010.datum005.translatedRoot
  t2 := Elkies28.K28Z010.datum006.translatedRoot
  exponent := Elkies28.K28Z010.datum004.exponent
  root0 := Elkies28.K28Z010.datum004.root
  root1 := Elkies28.K28Z010.datum005.root
  root2 := Elkies28.K28Z010.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143205)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57421, by decide⟩ ⟨57422, by decide⟩ ⟨57423, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143205) = [(57421, 2), (57422, 2), (57423, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum004 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum005 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum006 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum004 (mem287 Elkies28.K28Z010.datum004 hm0) ⟨57421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum005 (mem287 Elkies28.K28Z010.datum005 hm1) ⟨57422, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum006 (mem287 Elkies28.K28Z010.datum006 hm2) ⟨57423, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143205

namespace Row143206
local instance : Fact (Nat.Prime 714037) := ⟨Elkies28.K28Z010.datum009.prime⟩
noncomputable def split : SplitData 714037 where
  t0 := Elkies28.K28Z010.datum009.translatedRoot
  t1 := Elkies28.K28Z010.datum010.translatedRoot
  t2 := Elkies28.K28Z010.datum011.translatedRoot
  exponent := Elkies28.K28Z010.datum009.exponent
  root0 := Elkies28.K28Z010.datum009.root
  root1 := Elkies28.K28Z010.datum010.root
  root2 := Elkies28.K28Z010.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143206)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57426, by decide⟩ ⟨57427, by decide⟩ ⟨57428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143206) = [(57426, 2), (57427, 2), (57428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum009 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum010 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum011 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum009 (mem287 Elkies28.K28Z010.datum009 hm0) ⟨57426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum010 (mem287 Elkies28.K28Z010.datum010 hm1) ⟨57427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum011 (mem287 Elkies28.K28Z010.datum011 hm2) ⟨57428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143206

namespace Row143207
local instance : Fact (Nat.Prime 714199) := ⟨Elkies28.K28Z010.datum017.prime⟩
noncomputable def split : SplitData 714199 where
  t0 := Elkies28.K28Z010.datum017.translatedRoot
  t1 := Elkies28.K28Z010.datum018.translatedRoot
  t2 := Elkies28.K28Z010.datum019.translatedRoot
  exponent := Elkies28.K28Z010.datum017.exponent
  root0 := Elkies28.K28Z010.datum017.root
  root1 := Elkies28.K28Z010.datum018.root
  root2 := Elkies28.K28Z010.datum019.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143207)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57434, by decide⟩ ⟨57435, by decide⟩ ⟨57436, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143207) = [(57434, 2), (57435, 2), (57436, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum017 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum018 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum019 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum017 (mem287 Elkies28.K28Z010.datum017 hm0) ⟨57434, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum018 (mem287 Elkies28.K28Z010.datum018 hm1) ⟨57435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum019 (mem287 Elkies28.K28Z010.datum019 hm2) ⟨57436, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143207

namespace Row143208
local instance : Fact (Nat.Prime 714257) := ⟨Elkies28.K28Z010.datum022.prime⟩
noncomputable def split : SplitData 714257 where
  t0 := Elkies28.K28Z010.datum022.translatedRoot
  t1 := Elkies28.K28Z010.datum023.translatedRoot
  t2 := Elkies28.K28Z010.datum024.translatedRoot
  exponent := Elkies28.K28Z010.datum022.exponent
  root0 := Elkies28.K28Z010.datum022.root
  root1 := Elkies28.K28Z010.datum023.root
  root2 := Elkies28.K28Z010.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143208)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57439, by decide⟩ ⟨57440, by decide⟩ ⟨57441, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143208) = [(57439, 2), (57440, 2), (57441, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum022 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum023 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum024 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum022 (mem287 Elkies28.K28Z010.datum022 hm0) ⟨57439, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum023 (mem287 Elkies28.K28Z010.datum023 hm1) ⟨57440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum024 (mem287 Elkies28.K28Z010.datum024 hm2) ⟨57441, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143208

namespace Row143209
local instance : Fact (Nat.Prime 714361) := ⟨Elkies28.K28Z010.datum027.prime⟩
noncomputable def split : SplitData 714361 where
  t0 := Elkies28.K28Z010.datum027.translatedRoot
  t1 := Elkies28.K28Z010.datum028.translatedRoot
  t2 := Elkies28.K28Z010.datum029.translatedRoot
  exponent := Elkies28.K28Z010.datum027.exponent
  root0 := Elkies28.K28Z010.datum027.root
  root1 := Elkies28.K28Z010.datum028.root
  root2 := Elkies28.K28Z010.datum029.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143209)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57444, by decide⟩ ⟨57445, by decide⟩ ⟨57446, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143209) = [(57444, 2), (57445, 2), (57446, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum027 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum028 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum029 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum027 (mem287 Elkies28.K28Z010.datum027 hm0) ⟨57444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum028 (mem287 Elkies28.K28Z010.datum028 hm1) ⟨57445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum029 (mem287 Elkies28.K28Z010.datum029 hm2) ⟨57446, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143209

namespace Row143210
local instance : Fact (Nat.Prime 714377) := ⟨Elkies28.K28Z010.datum030.prime⟩
noncomputable def split : SplitData 714377 where
  t0 := Elkies28.K28Z010.datum030.translatedRoot
  t1 := Elkies28.K28Z010.datum031.translatedRoot
  t2 := Elkies28.K28Z010.datum032.translatedRoot
  exponent := Elkies28.K28Z010.datum030.exponent
  root0 := Elkies28.K28Z010.datum030.root
  root1 := Elkies28.K28Z010.datum031.root
  root2 := Elkies28.K28Z010.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143210)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57447, by decide⟩ ⟨57448, by decide⟩ ⟨57449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143210) = [(57447, 2), (57448, 2), (57449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum030 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum031 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum032 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum030 (mem287 Elkies28.K28Z010.datum030 hm0) ⟨57447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum031 (mem287 Elkies28.K28Z010.datum031 hm1) ⟨57448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum032 (mem287 Elkies28.K28Z010.datum032 hm2) ⟨57449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143210

namespace Row143211
local instance : Fact (Nat.Prime 714509) := ⟨Elkies28.K28Z010.datum035.prime⟩
noncomputable def split : SplitData 714509 where
  t0 := Elkies28.K28Z010.datum035.translatedRoot
  t1 := Elkies28.K28Z010.datum036.translatedRoot
  t2 := Elkies28.K28Z010.datum037.translatedRoot
  exponent := Elkies28.K28Z010.datum035.exponent
  root0 := Elkies28.K28Z010.datum035.root
  root1 := Elkies28.K28Z010.datum036.root
  root2 := Elkies28.K28Z010.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143211)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57452, by decide⟩ ⟨57453, by decide⟩ ⟨57454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143211) = [(57452, 2), (57453, 2), (57454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum035 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum036 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum037 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum035 (mem287 Elkies28.K28Z010.datum035 hm0) ⟨57452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum036 (mem287 Elkies28.K28Z010.datum036 hm1) ⟨57453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum037 (mem287 Elkies28.K28Z010.datum037 hm2) ⟨57454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143211

namespace Row143212
local instance : Fact (Nat.Prime 714557) := ⟨Elkies28.K28Z010.datum041.prime⟩
noncomputable def split : SplitData 714557 where
  t0 := Elkies28.K28Z010.datum041.translatedRoot
  t1 := Elkies28.K28Z010.datum042.translatedRoot
  t2 := Elkies28.K28Z010.datum043.translatedRoot
  exponent := Elkies28.K28Z010.datum041.exponent
  root0 := Elkies28.K28Z010.datum041.root
  root1 := Elkies28.K28Z010.datum042.root
  root2 := Elkies28.K28Z010.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143212)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57458, by decide⟩ ⟨57459, by decide⟩ ⟨57460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143212) = [(57458, 2), (57459, 2), (57460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum041 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum042 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum043 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum041 (mem287 Elkies28.K28Z010.datum041 hm0) ⟨57458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum042 (mem287 Elkies28.K28Z010.datum042 hm1) ⟨57459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum043 (mem287 Elkies28.K28Z010.datum043 hm2) ⟨57460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143212

namespace Row143213
local instance : Fact (Nat.Prime 714619) := ⟨Elkies28.K28Z010.datum046.prime⟩
noncomputable def split : SplitData 714619 where
  t0 := Elkies28.K28Z010.datum046.translatedRoot
  t1 := Elkies28.K28Z010.datum047.translatedRoot
  t2 := Elkies28.K28Z010.datum048.translatedRoot
  exponent := Elkies28.K28Z010.datum046.exponent
  root0 := Elkies28.K28Z010.datum046.root
  root1 := Elkies28.K28Z010.datum047.root
  root2 := Elkies28.K28Z010.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143213)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57463, by decide⟩ ⟨57464, by decide⟩ ⟨57465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143213) = [(57463, 2), (57464, 2), (57465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum046 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum047 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum048 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum046 (mem287 Elkies28.K28Z010.datum046 hm0) ⟨57463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum047 (mem287 Elkies28.K28Z010.datum047 hm1) ⟨57464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum048 (mem287 Elkies28.K28Z010.datum048 hm2) ⟨57465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143213

namespace Row143214
local instance : Fact (Nat.Prime 714773) := ⟨Elkies28.K28Z010.datum050.prime⟩
noncomputable def split : SplitData 714773 where
  t0 := Elkies28.K28Z010.datum050.translatedRoot
  t1 := Elkies28.K28Z010.datum051.translatedRoot
  t2 := Elkies28.K28Z010.datum052.translatedRoot
  exponent := Elkies28.K28Z010.datum050.exponent
  root0 := Elkies28.K28Z010.datum050.root
  root1 := Elkies28.K28Z010.datum051.root
  root2 := Elkies28.K28Z010.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143214)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57467, by decide⟩ ⟨57468, by decide⟩ ⟨57469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143214) = [(57467, 2), (57468, 2), (57469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum050 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum051 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum052 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum050 (mem287 Elkies28.K28Z010.datum050 hm0) ⟨57467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum051 (mem287 Elkies28.K28Z010.datum051 hm1) ⟨57468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum052 (mem287 Elkies28.K28Z010.datum052 hm2) ⟨57469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143214

namespace Row143215
local instance : Fact (Nat.Prime 714797) := ⟨Elkies28.K28Z010.datum054.prime⟩
noncomputable def split : SplitData 714797 where
  t0 := Elkies28.K28Z010.datum054.translatedRoot
  t1 := Elkies28.K28Z010.datum055.translatedRoot
  t2 := Elkies28.K28Z010.datum056.translatedRoot
  exponent := Elkies28.K28Z010.datum054.exponent
  root0 := Elkies28.K28Z010.datum054.root
  root1 := Elkies28.K28Z010.datum055.root
  root2 := Elkies28.K28Z010.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143215)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57471, by decide⟩ ⟨57472, by decide⟩ ⟨57473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143215) = [(57471, 2), (57472, 2), (57473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum054 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum055 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum056 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum054 (mem287 Elkies28.K28Z010.datum054 hm0) ⟨57471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum055 (mem287 Elkies28.K28Z010.datum055 hm1) ⟨57472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum056 (mem287 Elkies28.K28Z010.datum056 hm2) ⟨57473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143215

namespace Row143216
local instance : Fact (Nat.Prime 714919) := ⟨Elkies28.K28Z010.datum067.prime⟩
noncomputable def split : SplitData 714919 where
  t0 := Elkies28.K28Z010.datum067.translatedRoot
  t1 := Elkies28.K28Z010.datum068.translatedRoot
  t2 := Elkies28.K28Z010.datum069.translatedRoot
  exponent := Elkies28.K28Z010.datum067.exponent
  root0 := Elkies28.K28Z010.datum067.root
  root1 := Elkies28.K28Z010.datum068.root
  root2 := Elkies28.K28Z010.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143216)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57484, by decide⟩ ⟨57485, by decide⟩ ⟨57486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143216) = [(57484, 2), (57485, 2), (57486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum067 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum068 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum069 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum067 (mem287 Elkies28.K28Z010.datum067 hm0) ⟨57484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum068 (mem287 Elkies28.K28Z010.datum068 hm1) ⟨57485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum069 (mem287 Elkies28.K28Z010.datum069 hm2) ⟨57486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143216

namespace Row143217
local instance : Fact (Nat.Prime 715153) := ⟨Elkies28.K28Z010.datum082.prime⟩
noncomputable def split : SplitData 715153 where
  t0 := Elkies28.K28Z010.datum082.translatedRoot
  t1 := Elkies28.K28Z010.datum083.translatedRoot
  t2 := Elkies28.K28Z010.datum084.translatedRoot
  exponent := Elkies28.K28Z010.datum082.exponent
  root0 := Elkies28.K28Z010.datum082.root
  root1 := Elkies28.K28Z010.datum083.root
  root2 := Elkies28.K28Z010.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143217)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57499, by decide⟩ ⟨57500, by decide⟩ ⟨57501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143217) = [(57499, 2), (57500, 2), (57501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum082 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum083 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum084 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum082 (mem287 Elkies28.K28Z010.datum082 hm0) ⟨57499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum083 (mem287 Elkies28.K28Z010.datum083 hm1) ⟨57500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum084 (mem287 Elkies28.K28Z010.datum084 hm2) ⟨57501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143217

namespace Row143218
local instance : Fact (Nat.Prime 715171) := ⟨Elkies28.K28Z010.datum086.prime⟩
noncomputable def split : SplitData 715171 where
  t0 := Elkies28.K28Z010.datum086.translatedRoot
  t1 := Elkies28.K28Z010.datum087.translatedRoot
  t2 := Elkies28.K28Z010.datum088.translatedRoot
  exponent := Elkies28.K28Z010.datum086.exponent
  root0 := Elkies28.K28Z010.datum086.root
  root1 := Elkies28.K28Z010.datum087.root
  root2 := Elkies28.K28Z010.datum088.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143218)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57503, by decide⟩ ⟨57504, by decide⟩ ⟨57505, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143218) = [(57503, 2), (57504, 2), (57505, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum086 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum087 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum088 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum086 (mem287 Elkies28.K28Z010.datum086 hm0) ⟨57503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum087 (mem287 Elkies28.K28Z010.datum087 hm1) ⟨57504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum088 (mem287 Elkies28.K28Z010.datum088 hm2) ⟨57505, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143218

namespace Row143219
local instance : Fact (Nat.Prime 715397) := ⟨Elkies28.K28Z010.datum098.prime⟩
noncomputable def split : SplitData 715397 where
  t0 := Elkies28.K28Z010.datum098.translatedRoot
  t1 := Elkies28.K28Z010.datum099.translatedRoot
  t2 := Elkies28.K28Z010.datum100.translatedRoot
  exponent := Elkies28.K28Z010.datum098.exponent
  root0 := Elkies28.K28Z010.datum098.root
  root1 := Elkies28.K28Z010.datum099.root
  root2 := Elkies28.K28Z010.datum100.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143219)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57515, by decide⟩ ⟨57516, by decide⟩ ⟨57517, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143219) = [(57515, 2), (57516, 2), (57517, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum098 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum099 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum100 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum098 (mem287 Elkies28.K28Z010.datum098 hm0) ⟨57515, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum099 (mem287 Elkies28.K28Z010.datum099 hm1) ⟨57516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum100 (mem287 Elkies28.K28Z010.datum100 hm2) ⟨57517, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143219

namespace Row143220
local instance : Fact (Nat.Prime 715441) := ⟨Elkies28.K28Z010.datum103.prime⟩
noncomputable def split : SplitData 715441 where
  t0 := Elkies28.K28Z010.datum103.translatedRoot
  t1 := Elkies28.K28Z010.datum104.translatedRoot
  t2 := Elkies28.K28Z010.datum105.translatedRoot
  exponent := Elkies28.K28Z010.datum103.exponent
  root0 := Elkies28.K28Z010.datum103.root
  root1 := Elkies28.K28Z010.datum104.root
  root2 := Elkies28.K28Z010.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143220)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57520, by decide⟩ ⟨57521, by decide⟩ ⟨57522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143220) = [(57520, 2), (57521, 2), (57522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum103 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum104 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum105 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum103 (mem287 Elkies28.K28Z010.datum103 hm0) ⟨57520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum104 (mem287 Elkies28.K28Z010.datum104 hm1) ⟨57521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum105 (mem287 Elkies28.K28Z010.datum105 hm2) ⟨57522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143220

namespace Row143221
local instance : Fact (Nat.Prime 715579) := ⟨Elkies28.K28Z010.datum114.prime⟩
noncomputable def split : SplitData 715579 where
  t0 := Elkies28.K28Z010.datum114.translatedRoot
  t1 := Elkies28.K28Z010.datum115.translatedRoot
  t2 := Elkies28.K28Z010.datum116.translatedRoot
  exponent := Elkies28.K28Z010.datum114.exponent
  root0 := Elkies28.K28Z010.datum114.root
  root1 := Elkies28.K28Z010.datum115.root
  root2 := Elkies28.K28Z010.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143221)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57531, by decide⟩ ⟨57532, by decide⟩ ⟨57533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143221) = [(57531, 2), (57532, 2), (57533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum114 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum115 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum116 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum114 (mem287 Elkies28.K28Z010.datum114 hm0) ⟨57531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum115 (mem287 Elkies28.K28Z010.datum115 hm1) ⟨57532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum116 (mem287 Elkies28.K28Z010.datum116 hm2) ⟨57533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143221

namespace Row143222
local instance : Fact (Nat.Prime 715777) := ⟨Elkies28.K28Z010.datum122.prime⟩
noncomputable def split : SplitData 715777 where
  t0 := Elkies28.K28Z010.datum122.translatedRoot
  t1 := Elkies28.K28Z010.datum123.translatedRoot
  t2 := Elkies28.K28Z010.datum124.translatedRoot
  exponent := Elkies28.K28Z010.datum122.exponent
  root0 := Elkies28.K28Z010.datum122.root
  root1 := Elkies28.K28Z010.datum123.root
  root2 := Elkies28.K28Z010.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143222)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57539, by decide⟩ ⟨57540, by decide⟩ ⟨57541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143222) = [(57539, 2), (57540, 2), (57541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum122 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum123 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum124 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum122 (mem287 Elkies28.K28Z010.datum122 hm0) ⟨57539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum123 (mem287 Elkies28.K28Z010.datum123 hm1) ⟨57540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum124 (mem287 Elkies28.K28Z010.datum124 hm2) ⟨57541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143222

namespace Row143223
local instance : Fact (Nat.Prime 715889) := ⟨Elkies28.K28Z010.datum132.prime⟩
noncomputable def split : SplitData 715889 where
  t0 := Elkies28.K28Z010.datum132.translatedRoot
  t1 := Elkies28.K28Z010.datum133.translatedRoot
  t2 := Elkies28.K28Z010.datum134.translatedRoot
  exponent := Elkies28.K28Z010.datum132.exponent
  root0 := Elkies28.K28Z010.datum132.root
  root1 := Elkies28.K28Z010.datum133.root
  root2 := Elkies28.K28Z010.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143223)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57549, by decide⟩ ⟨57550, by decide⟩ ⟨57551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143223) = [(57549, 2), (57550, 2), (57551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum132 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum133 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum134 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum132 (mem287 Elkies28.K28Z010.datum132 hm0) ⟨57549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum133 (mem287 Elkies28.K28Z010.datum133 hm1) ⟨57550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum134 (mem287 Elkies28.K28Z010.datum134 hm2) ⟨57551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143223

namespace Row143224
local instance : Fact (Nat.Prime 715903) := ⟨Elkies28.K28Z010.datum135.prime⟩
noncomputable def split : SplitData 715903 where
  t0 := Elkies28.K28Z010.datum135.translatedRoot
  t1 := Elkies28.K28Z010.datum136.translatedRoot
  t2 := Elkies28.K28Z010.datum137.translatedRoot
  exponent := Elkies28.K28Z010.datum135.exponent
  root0 := Elkies28.K28Z010.datum135.root
  root1 := Elkies28.K28Z010.datum136.root
  root2 := Elkies28.K28Z010.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143224)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57552, by decide⟩ ⟨57553, by decide⟩ ⟨57554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143224) = [(57552, 2), (57553, 2), (57554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum135 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum136 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum137 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum135 (mem287 Elkies28.K28Z010.datum135 hm0) ⟨57552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum136 (mem287 Elkies28.K28Z010.datum136 hm1) ⟨57553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum137 (mem287 Elkies28.K28Z010.datum137 hm2) ⟨57554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143224

namespace Row143225
local instance : Fact (Nat.Prime 715909) := ⟨Elkies28.K28Z010.datum138.prime⟩
noncomputable def split : SplitData 715909 where
  t0 := Elkies28.K28Z010.datum138.translatedRoot
  t1 := Elkies28.K28Z010.datum139.translatedRoot
  t2 := Elkies28.K28Z010.datum140.translatedRoot
  exponent := Elkies28.K28Z010.datum138.exponent
  root0 := Elkies28.K28Z010.datum138.root
  root1 := Elkies28.K28Z010.datum139.root
  root2 := Elkies28.K28Z010.datum140.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143225)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57555, by decide⟩ ⟨57556, by decide⟩ ⟨57557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143225) = [(57555, 2), (57556, 2), (57557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum138 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum139 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum140 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum138 (mem287 Elkies28.K28Z010.datum138 hm0) ⟨57555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum139 (mem287 Elkies28.K28Z010.datum139 hm1) ⟨57556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum140 (mem287 Elkies28.K28Z010.datum140 hm2) ⟨57557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143225

namespace Row143226
local instance : Fact (Nat.Prime 715919) := ⟨Elkies28.K28Z010.datum141.prime⟩
noncomputable def split : SplitData 715919 where
  t0 := Elkies28.K28Z010.datum141.translatedRoot
  t1 := Elkies28.K28Z010.datum142.translatedRoot
  t2 := Elkies28.K28Z010.datum143.translatedRoot
  exponent := Elkies28.K28Z010.datum141.exponent
  root0 := Elkies28.K28Z010.datum141.root
  root1 := Elkies28.K28Z010.datum142.root
  root2 := Elkies28.K28Z010.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143226)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57558, by decide⟩ ⟨57559, by decide⟩ ⟨57560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143226) = [(57558, 2), (57559, 2), (57560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum141 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum142 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum143 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum141 (mem287 Elkies28.K28Z010.datum141 hm0) ⟨57558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum142 (mem287 Elkies28.K28Z010.datum142 hm1) ⟨57559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum143 (mem287 Elkies28.K28Z010.datum143 hm2) ⟨57560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143226

namespace Row143227
local instance : Fact (Nat.Prime 715927) := ⟨Elkies28.K28Z010.datum144.prime⟩
noncomputable def split : SplitData 715927 where
  t0 := Elkies28.K28Z010.datum144.translatedRoot
  t1 := Elkies28.K28Z010.datum145.translatedRoot
  t2 := Elkies28.K28Z010.datum146.translatedRoot
  exponent := Elkies28.K28Z010.datum144.exponent
  root0 := Elkies28.K28Z010.datum144.root
  root1 := Elkies28.K28Z010.datum145.root
  root2 := Elkies28.K28Z010.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143227)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57561, by decide⟩ ⟨57562, by decide⟩ ⟨57563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143227) = [(57561, 2), (57562, 2), (57563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum144 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum145 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum146 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum144 (mem287 Elkies28.K28Z010.datum144 hm0) ⟨57561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum145 (mem287 Elkies28.K28Z010.datum145 hm1) ⟨57562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum146 (mem287 Elkies28.K28Z010.datum146 hm2) ⟨57563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143227

namespace Row143228
local instance : Fact (Nat.Prime 715961) := ⟨Elkies28.K28Z010.datum148.prime⟩
noncomputable def split : SplitData 715961 where
  t0 := Elkies28.K28Z010.datum148.translatedRoot
  t1 := Elkies28.K28Z010.datum149.translatedRoot
  t2 := Elkies28.K28Z010.datum150.translatedRoot
  exponent := Elkies28.K28Z010.datum148.exponent
  root0 := Elkies28.K28Z010.datum148.root
  root1 := Elkies28.K28Z010.datum149.root
  root2 := Elkies28.K28Z010.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143228)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57565, by decide⟩ ⟨57566, by decide⟩ ⟨57567, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143228) = [(57565, 2), (57566, 2), (57567, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum148 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum149 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum150 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum148 (mem287 Elkies28.K28Z010.datum148 hm0) ⟨57565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum149 (mem287 Elkies28.K28Z010.datum149 hm1) ⟨57566, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum150 (mem287 Elkies28.K28Z010.datum150 hm2) ⟨57567, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143228

namespace Row143229
local instance : Fact (Nat.Prime 715991) := ⟨Elkies28.K28Z010.datum153.prime⟩
noncomputable def split : SplitData 715991 where
  t0 := Elkies28.K28Z010.datum153.translatedRoot
  t1 := Elkies28.K28Z010.datum154.translatedRoot
  t2 := Elkies28.K28Z010.datum155.translatedRoot
  exponent := Elkies28.K28Z010.datum153.exponent
  root0 := Elkies28.K28Z010.datum153.root
  root1 := Elkies28.K28Z010.datum154.root
  root2 := Elkies28.K28Z010.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143229)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57570, by decide⟩ ⟨57571, by decide⟩ ⟨57572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143229) = [(57570, 2), (57571, 2), (57572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum153 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum154 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum155 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum153 (mem287 Elkies28.K28Z010.datum153 hm0) ⟨57570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum154 (mem287 Elkies28.K28Z010.datum154 hm1) ⟨57571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum155 (mem287 Elkies28.K28Z010.datum155 hm2) ⟨57572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143229

namespace Row143230
local instance : Fact (Nat.Prime 716087) := ⟨Elkies28.K28Z010.datum158.prime⟩
noncomputable def split : SplitData 716087 where
  t0 := Elkies28.K28Z010.datum158.translatedRoot
  t1 := Elkies28.K28Z010.datum159.translatedRoot
  t2 := Elkies28.K28Z010.datum160.translatedRoot
  exponent := Elkies28.K28Z010.datum158.exponent
  root0 := Elkies28.K28Z010.datum158.root
  root1 := Elkies28.K28Z010.datum159.root
  root2 := Elkies28.K28Z010.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143230)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57575, by decide⟩ ⟨57576, by decide⟩ ⟨57577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143230) = [(57575, 2), (57576, 2), (57577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum158 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum159 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum160 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum158 (mem287 Elkies28.K28Z010.datum158 hm0) ⟨57575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum159 (mem287 Elkies28.K28Z010.datum159 hm1) ⟨57576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum160 (mem287 Elkies28.K28Z010.datum160 hm2) ⟨57577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143230

namespace Row143231
local instance : Fact (Nat.Prime 716123) := ⟨Elkies28.K28Z010.datum162.prime⟩
noncomputable def split : SplitData 716123 where
  t0 := Elkies28.K28Z010.datum162.translatedRoot
  t1 := Elkies28.K28Z010.datum163.translatedRoot
  t2 := Elkies28.K28Z010.datum164.translatedRoot
  exponent := Elkies28.K28Z010.datum162.exponent
  root0 := Elkies28.K28Z010.datum162.root
  root1 := Elkies28.K28Z010.datum163.root
  root2 := Elkies28.K28Z010.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143231)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57579, by decide⟩ ⟨57580, by decide⟩ ⟨57581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143231) = [(57579, 2), (57580, 2), (57581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum162 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum163 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum164 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum162 (mem287 Elkies28.K28Z010.datum162 hm0) ⟨57579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum163 (mem287 Elkies28.K28Z010.datum163 hm1) ⟨57580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum164 (mem287 Elkies28.K28Z010.datum164 hm2) ⟨57581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143231

namespace Row143232
local instance : Fact (Nat.Prime 716257) := ⟨Elkies28.K28Z010.datum168.prime⟩
noncomputable def split : SplitData 716257 where
  t0 := Elkies28.K28Z010.datum168.translatedRoot
  t1 := Elkies28.K28Z010.datum169.translatedRoot
  t2 := Elkies28.K28Z010.datum170.translatedRoot
  exponent := Elkies28.K28Z010.datum168.exponent
  root0 := Elkies28.K28Z010.datum168.root
  root1 := Elkies28.K28Z010.datum169.root
  root2 := Elkies28.K28Z010.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143232)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57585, by decide⟩ ⟨57586, by decide⟩ ⟨57587, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143232) = [(57585, 2), (57586, 2), (57587, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum168 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum169 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum170 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum168 (mem287 Elkies28.K28Z010.datum168 hm0) ⟨57585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum169 (mem287 Elkies28.K28Z010.datum169 hm1) ⟨57586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum170 (mem287 Elkies28.K28Z010.datum170 hm2) ⟨57587, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143232

namespace Row143233
local instance : Fact (Nat.Prime 716291) := ⟨Elkies28.K28Z010.datum171.prime⟩
noncomputable def split : SplitData 716291 where
  t0 := Elkies28.K28Z010.datum171.translatedRoot
  t1 := Elkies28.K28Z010.datum172.translatedRoot
  t2 := Elkies28.K28Z010.datum173.translatedRoot
  exponent := Elkies28.K28Z010.datum171.exponent
  root0 := Elkies28.K28Z010.datum171.root
  root1 := Elkies28.K28Z010.datum172.root
  root2 := Elkies28.K28Z010.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143233)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57588, by decide⟩ ⟨57589, by decide⟩ ⟨57590, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143233) = [(57588, 2), (57589, 2), (57590, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum171 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum172 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum173 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum171 (mem287 Elkies28.K28Z010.datum171 hm0) ⟨57588, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum172 (mem287 Elkies28.K28Z010.datum172 hm1) ⟨57589, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum173 (mem287 Elkies28.K28Z010.datum173 hm2) ⟨57590, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143233

namespace Row143234
local instance : Fact (Nat.Prime 716299) := ⟨Elkies28.K28Z010.datum174.prime⟩
noncomputable def split : SplitData 716299 where
  t0 := Elkies28.K28Z010.datum174.translatedRoot
  t1 := Elkies28.K28Z010.datum175.translatedRoot
  t2 := Elkies28.K28Z010.datum176.translatedRoot
  exponent := Elkies28.K28Z010.datum174.exponent
  root0 := Elkies28.K28Z010.datum174.root
  root1 := Elkies28.K28Z010.datum175.root
  root2 := Elkies28.K28Z010.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143234)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57591, by decide⟩ ⟨57592, by decide⟩ ⟨57593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143234) = [(57591, 2), (57592, 2), (57593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum174 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum175 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum176 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum174 (mem287 Elkies28.K28Z010.datum174 hm0) ⟨57591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum175 (mem287 Elkies28.K28Z010.datum175 hm1) ⟨57592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum176 (mem287 Elkies28.K28Z010.datum176 hm2) ⟨57593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143234

namespace Row143235
local instance : Fact (Nat.Prime 716399) := ⟨Elkies28.K28Z010.datum179.prime⟩
noncomputable def split : SplitData 716399 where
  t0 := Elkies28.K28Z010.datum179.translatedRoot
  t1 := Elkies28.K28Z010.datum180.translatedRoot
  t2 := Elkies28.K28Z010.datum181.translatedRoot
  exponent := Elkies28.K28Z010.datum179.exponent
  root0 := Elkies28.K28Z010.datum179.root
  root1 := Elkies28.K28Z010.datum180.root
  root2 := Elkies28.K28Z010.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143235)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57596, by decide⟩ ⟨57597, by decide⟩ ⟨57598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143235) = [(57596, 2), (57597, 2), (57598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum179 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum180 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum181 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum179 (mem287 Elkies28.K28Z010.datum179 hm0) ⟨57596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum180 (mem287 Elkies28.K28Z010.datum180 hm1) ⟨57597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum181 (mem287 Elkies28.K28Z010.datum181 hm2) ⟨57598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143235

namespace Row143236
local instance : Fact (Nat.Prime 716413) := ⟨Elkies28.K28Z010.datum182.prime⟩
noncomputable def split : SplitData 716413 where
  t0 := Elkies28.K28Z010.datum182.translatedRoot
  t1 := Elkies28.K28Z010.datum183.translatedRoot
  t2 := Elkies28.K28Z010.datum184.translatedRoot
  exponent := Elkies28.K28Z010.datum182.exponent
  root0 := Elkies28.K28Z010.datum182.root
  root1 := Elkies28.K28Z010.datum183.root
  root2 := Elkies28.K28Z010.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143236)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57599, by decide⟩ ⟨57600, by decide⟩ ⟨57601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143236) = [(57599, 2), (57600, 2), (57601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum182 ∈ Elkies28.K28C287.rawData := by simp [Elkies28.K28C287.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum183 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum184 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum182 (mem287 Elkies28.K28Z010.datum182 hm0) ⟨57599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum183 (mem288 Elkies28.K28Z010.datum183 hm1) ⟨57600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum184 (mem288 Elkies28.K28Z010.datum184 hm2) ⟨57601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143236

namespace Row143237
local instance : Fact (Nat.Prime 716693) := ⟨Elkies28.K28Z010.datum199.prime⟩
noncomputable def split : SplitData 716693 where
  t0 := Elkies28.K28Z010.datum199.translatedRoot
  t1 := Elkies28.K28Z010.datum200.translatedRoot
  t2 := Elkies28.K28Z010.datum201.translatedRoot
  exponent := Elkies28.K28Z010.datum199.exponent
  root0 := Elkies28.K28Z010.datum199.root
  root1 := Elkies28.K28Z010.datum200.root
  root2 := Elkies28.K28Z010.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143237)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57616, by decide⟩ ⟨57617, by decide⟩ ⟨57618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143237) = [(57616, 2), (57617, 2), (57618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum199 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum200 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum201 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum199 (mem288 Elkies28.K28Z010.datum199 hm0) ⟨57616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum200 (mem288 Elkies28.K28Z010.datum200 hm1) ⟨57617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum201 (mem288 Elkies28.K28Z010.datum201 hm2) ⟨57618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143237

namespace Row143238
local instance : Fact (Nat.Prime 716713) := ⟨Elkies28.K28Z010.datum202.prime⟩
noncomputable def split : SplitData 716713 where
  t0 := Elkies28.K28Z010.datum202.translatedRoot
  t1 := Elkies28.K28Z010.datum203.translatedRoot
  t2 := Elkies28.K28Z010.datum204.translatedRoot
  exponent := Elkies28.K28Z010.datum202.exponent
  root0 := Elkies28.K28Z010.datum202.root
  root1 := Elkies28.K28Z010.datum203.root
  root2 := Elkies28.K28Z010.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143238)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57619, by decide⟩ ⟨57620, by decide⟩ ⟨57621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143238) = [(57619, 2), (57620, 2), (57621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum202 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum203 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum204 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum202 (mem288 Elkies28.K28Z010.datum202 hm0) ⟨57619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum203 (mem288 Elkies28.K28Z010.datum203 hm1) ⟨57620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum204 (mem288 Elkies28.K28Z010.datum204 hm2) ⟨57621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143238

namespace Row143239
local instance : Fact (Nat.Prime 716741) := ⟨Elkies28.K28Z010.datum206.prime⟩
noncomputable def split : SplitData 716741 where
  t0 := Elkies28.K28Z010.datum206.translatedRoot
  t1 := Elkies28.K28Z010.datum207.translatedRoot
  t2 := Elkies28.K28Z010.datum208.translatedRoot
  exponent := Elkies28.K28Z010.datum206.exponent
  root0 := Elkies28.K28Z010.datum206.root
  root1 := Elkies28.K28Z010.datum207.root
  root2 := Elkies28.K28Z010.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143239)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57623, by decide⟩ ⟨57624, by decide⟩ ⟨57625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143239) = [(57623, 2), (57624, 2), (57625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum206 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum207 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum208 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum206 (mem288 Elkies28.K28Z010.datum206 hm0) ⟨57623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum207 (mem288 Elkies28.K28Z010.datum207 hm1) ⟨57624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum208 (mem288 Elkies28.K28Z010.datum208 hm2) ⟨57625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143239

namespace Row143240
local instance : Fact (Nat.Prime 716819) := ⟨Elkies28.K28Z010.datum211.prime⟩
noncomputable def split : SplitData 716819 where
  t0 := Elkies28.K28Z010.datum211.translatedRoot
  t1 := Elkies28.K28Z010.datum212.translatedRoot
  t2 := Elkies28.K28Z010.datum213.translatedRoot
  exponent := Elkies28.K28Z010.datum211.exponent
  root0 := Elkies28.K28Z010.datum211.root
  root1 := Elkies28.K28Z010.datum212.root
  root2 := Elkies28.K28Z010.datum213.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143240)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57628, by decide⟩ ⟨57629, by decide⟩ ⟨57630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143240) = [(57628, 2), (57629, 2), (57630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum211 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum212 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum213 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum211 (mem288 Elkies28.K28Z010.datum211 hm0) ⟨57628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum212 (mem288 Elkies28.K28Z010.datum212 hm1) ⟨57629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum213 (mem288 Elkies28.K28Z010.datum213 hm2) ⟨57630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143240

namespace Row143241
local instance : Fact (Nat.Prime 716897) := ⟨Elkies28.K28Z010.datum216.prime⟩
noncomputable def split : SplitData 716897 where
  t0 := Elkies28.K28Z010.datum216.translatedRoot
  t1 := Elkies28.K28Z010.datum217.translatedRoot
  t2 := Elkies28.K28Z010.datum218.translatedRoot
  exponent := Elkies28.K28Z010.datum216.exponent
  root0 := Elkies28.K28Z010.datum216.root
  root1 := Elkies28.K28Z010.datum217.root
  root2 := Elkies28.K28Z010.datum218.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143241)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57633, by decide⟩ ⟨57634, by decide⟩ ⟨57635, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143241) = [(57633, 2), (57634, 2), (57635, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum216 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum217 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum218 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum216 (mem288 Elkies28.K28Z010.datum216 hm0) ⟨57633, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum217 (mem288 Elkies28.K28Z010.datum217 hm1) ⟨57634, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum218 (mem288 Elkies28.K28Z010.datum218 hm2) ⟨57635, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143241

namespace Row143242
local instance : Fact (Nat.Prime 717047) := ⟨Elkies28.K28Z010.datum224.prime⟩
noncomputable def split : SplitData 717047 where
  t0 := Elkies28.K28Z010.datum224.translatedRoot
  t1 := Elkies28.K28Z010.datum225.translatedRoot
  t2 := Elkies28.K28Z010.datum226.translatedRoot
  exponent := Elkies28.K28Z010.datum224.exponent
  root0 := Elkies28.K28Z010.datum224.root
  root1 := Elkies28.K28Z010.datum225.root
  root2 := Elkies28.K28Z010.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143242)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57641, by decide⟩ ⟨57642, by decide⟩ ⟨57643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143242) = [(57641, 2), (57642, 2), (57643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum224 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum225 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum226 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum224 (mem288 Elkies28.K28Z010.datum224 hm0) ⟨57641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum225 (mem288 Elkies28.K28Z010.datum225 hm1) ⟨57642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum226 (mem288 Elkies28.K28Z010.datum226 hm2) ⟨57643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143242

namespace Row143243
local instance : Fact (Nat.Prime 717127) := ⟨Elkies28.K28Z010.datum231.prime⟩
noncomputable def split : SplitData 717127 where
  t0 := Elkies28.K28Z010.datum231.translatedRoot
  t1 := Elkies28.K28Z010.datum232.translatedRoot
  t2 := Elkies28.K28Z010.datum233.translatedRoot
  exponent := Elkies28.K28Z010.datum231.exponent
  root0 := Elkies28.K28Z010.datum231.root
  root1 := Elkies28.K28Z010.datum232.root
  root2 := Elkies28.K28Z010.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143243)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57648, by decide⟩ ⟨57649, by decide⟩ ⟨57650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143243) = [(57648, 2), (57649, 2), (57650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum231 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum232 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum233 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum231 (mem288 Elkies28.K28Z010.datum231 hm0) ⟨57648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum232 (mem288 Elkies28.K28Z010.datum232 hm1) ⟨57649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum233 (mem288 Elkies28.K28Z010.datum233 hm2) ⟨57650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143243

namespace Row143244
local instance : Fact (Nat.Prime 717229) := ⟨Elkies28.K28Z010.datum236.prime⟩
noncomputable def split : SplitData 717229 where
  t0 := Elkies28.K28Z010.datum236.translatedRoot
  t1 := Elkies28.K28Z010.datum237.translatedRoot
  t2 := Elkies28.K28Z010.datum238.translatedRoot
  exponent := Elkies28.K28Z010.datum236.exponent
  root0 := Elkies28.K28Z010.datum236.root
  root1 := Elkies28.K28Z010.datum237.root
  root2 := Elkies28.K28Z010.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143244)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57653, by decide⟩ ⟨57654, by decide⟩ ⟨57655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143244) = [(57653, 2), (57654, 2), (57655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum236 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum237 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum238 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum236 (mem288 Elkies28.K28Z010.datum236 hm0) ⟨57653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum237 (mem288 Elkies28.K28Z010.datum237 hm1) ⟨57654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum238 (mem288 Elkies28.K28Z010.datum238 hm2) ⟨57655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143244

namespace Row143245
local instance : Fact (Nat.Prime 717331) := ⟨Elkies28.K28Z010.datum242.prime⟩
noncomputable def split : SplitData 717331 where
  t0 := Elkies28.K28Z010.datum242.translatedRoot
  t1 := Elkies28.K28Z010.datum243.translatedRoot
  t2 := Elkies28.K28Z010.datum244.translatedRoot
  exponent := Elkies28.K28Z010.datum242.exponent
  root0 := Elkies28.K28Z010.datum242.root
  root1 := Elkies28.K28Z010.datum243.root
  root2 := Elkies28.K28Z010.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143245)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57659, by decide⟩ ⟨57660, by decide⟩ ⟨57661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143245) = [(57659, 2), (57660, 2), (57661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum242 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum243 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum244 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum242 (mem288 Elkies28.K28Z010.datum242 hm0) ⟨57659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum243 (mem288 Elkies28.K28Z010.datum243 hm1) ⟨57660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum244 (mem288 Elkies28.K28Z010.datum244 hm2) ⟨57661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143245

namespace Row143246
local instance : Fact (Nat.Prime 717341) := ⟨Elkies28.K28Z010.datum245.prime⟩
noncomputable def split : SplitData 717341 where
  t0 := Elkies28.K28Z010.datum245.translatedRoot
  t1 := Elkies28.K28Z010.datum246.translatedRoot
  t2 := Elkies28.K28Z010.datum247.translatedRoot
  exponent := Elkies28.K28Z010.datum245.exponent
  root0 := Elkies28.K28Z010.datum245.root
  root1 := Elkies28.K28Z010.datum246.root
  root2 := Elkies28.K28Z010.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143246)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57662, by decide⟩ ⟨57663, by decide⟩ ⟨57664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143246) = [(57662, 2), (57663, 2), (57664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum245 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum246 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum247 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum245 (mem288 Elkies28.K28Z010.datum245 hm0) ⟨57662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum246 (mem288 Elkies28.K28Z010.datum246 hm1) ⟨57663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum247 (mem288 Elkies28.K28Z010.datum247 hm2) ⟨57664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143246

namespace Row143247
local instance : Fact (Nat.Prime 717427) := ⟨Elkies28.K28Z010.datum250.prime⟩
noncomputable def split : SplitData 717427 where
  t0 := Elkies28.K28Z010.datum250.translatedRoot
  t1 := Elkies28.K28Z010.datum251.translatedRoot
  t2 := Elkies28.K28Z010.datum252.translatedRoot
  exponent := Elkies28.K28Z010.datum250.exponent
  root0 := Elkies28.K28Z010.datum250.root
  root1 := Elkies28.K28Z010.datum251.root
  root2 := Elkies28.K28Z010.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 143247)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨57667, by decide⟩ ⟨57668, by decide⟩ ⟨57669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 143247) = [(57667, 2), (57668, 2), (57669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum250 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum251 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z010.datum252 ∈ Elkies28.K28C288.rawData := by simp [Elkies28.K28C288.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z010.datum250 (mem288 Elkies28.K28Z010.datum250 hm0) ⟨57667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum251 (mem288 Elkies28.K28Z010.datum251 hm1) ⟨57668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z010.datum252 (mem288 Elkies28.K28Z010.datum252 hm2) ⟨57669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row143247

def part000 : List (Fin 149155) := [rowFin 143148, rowFin 143149, rowFin 143150, rowFin 143151, rowFin 143152, rowFin 143153, rowFin 143154, rowFin 143155, rowFin 143156, rowFin 143157]

def part001 : List (Fin 149155) := [rowFin 143158, rowFin 143159, rowFin 143160, rowFin 143161, rowFin 143162, rowFin 143163, rowFin 143164, rowFin 143165, rowFin 143166, rowFin 143167]

def part002 : List (Fin 149155) := [rowFin 143168, rowFin 143169, rowFin 143170, rowFin 143171, rowFin 143172, rowFin 143173, rowFin 143174, rowFin 143175, rowFin 143176, rowFin 143177]

def part003 : List (Fin 149155) := [rowFin 143178, rowFin 143179, rowFin 143180, rowFin 143181, rowFin 143182, rowFin 143183, rowFin 143184, rowFin 143185, rowFin 143186, rowFin 143187]

def part004 : List (Fin 149155) := [rowFin 143188, rowFin 143189, rowFin 143190, rowFin 143191, rowFin 143192, rowFin 143193, rowFin 143194, rowFin 143195, rowFin 143196, rowFin 143197]

def part005 : List (Fin 149155) := [rowFin 143198, rowFin 143199, rowFin 143200, rowFin 143201, rowFin 143202, rowFin 143203, rowFin 143204, rowFin 143205, rowFin 143206, rowFin 143207]

def part006 : List (Fin 149155) := [rowFin 143208, rowFin 143209, rowFin 143210, rowFin 143211, rowFin 143212, rowFin 143213, rowFin 143214, rowFin 143215, rowFin 143216, rowFin 143217]

def part007 : List (Fin 149155) := [rowFin 143218, rowFin 143219, rowFin 143220, rowFin 143221, rowFin 143222, rowFin 143223, rowFin 143224, rowFin 143225, rowFin 143226, rowFin 143227]

def part008 : List (Fin 149155) := [rowFin 143228, rowFin 143229, rowFin 143230, rowFin 143231, rowFin 143232, rowFin 143233, rowFin 143234, rowFin 143235, rowFin 143236, rowFin 143237]

def part009 : List (Fin 149155) := [rowFin 143238, rowFin 143239, rowFin 143240, rowFin 143241, rowFin 143242, rowFin 143243, rowFin 143244, rowFin 143245, rowFin 143246, rowFin 143247]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143148.done (And.intro Row143149.done (And.intro Row143150.done (And.intro Row143151.done (And.intro Row143152.done (And.intro Row143153.done (And.intro Row143154.done (And.intro Row143155.done (And.intro Row143156.done (Row143157.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143158.done (And.intro Row143159.done (And.intro Row143160.done (And.intro Row143161.done (And.intro Row143162.done (And.intro Row143163.done (And.intro Row143164.done (And.intro Row143165.done (And.intro Row143166.done (Row143167.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143168.done (And.intro Row143169.done (And.intro Row143170.done (And.intro Row143171.done (And.intro Row143172.done (And.intro Row143173.done (And.intro Row143174.done (And.intro Row143175.done (And.intro Row143176.done (Row143177.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143178.done (And.intro Row143179.done (And.intro Row143180.done (And.intro Row143181.done (And.intro Row143182.done (And.intro Row143183.done (And.intro Row143184.done (And.intro Row143185.done (And.intro Row143186.done (Row143187.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143188.done (And.intro Row143189.done (And.intro Row143190.done (And.intro Row143191.done (And.intro Row143192.done (And.intro Row143193.done (And.intro Row143194.done (And.intro Row143195.done (And.intro Row143196.done (Row143197.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143198.done (And.intro Row143199.done (And.intro Row143200.done (And.intro Row143201.done (And.intro Row143202.done (And.intro Row143203.done (And.intro Row143204.done (And.intro Row143205.done (And.intro Row143206.done (Row143207.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143208.done (And.intro Row143209.done (And.intro Row143210.done (And.intro Row143211.done (And.intro Row143212.done (And.intro Row143213.done (And.intro Row143214.done (And.intro Row143215.done (And.intro Row143216.done (Row143217.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143218.done (And.intro Row143219.done (And.intro Row143220.done (And.intro Row143221.done (And.intro Row143222.done (And.intro Row143223.done (And.intro Row143224.done (And.intro Row143225.done (And.intro Row143226.done (Row143227.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143228.done (And.intro Row143229.done (And.intro Row143230.done (And.intro Row143231.done (And.intro Row143232.done (And.intro Row143233.done (And.intro Row143234.done (And.intro Row143235.done (And.intro Row143236.done (Row143237.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row143238.done (And.intro Row143239.done (And.intro Row143240.done (And.intro Row143241.done (And.intro Row143242.done (And.intro Row143243.done (And.intro Row143244.done (And.intro Row143245.done (And.intro Row143246.done (Row143247.done)))))))))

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
end Elkies28.ScalarShards.G096
