import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q022
import roots.K28Q023

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G045
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem131 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C131.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

private lemma mem132 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C132.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))

private lemma mem133 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C133.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))

private lemma mem134 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C134.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))

namespace Row138048
local instance : Fact (Nat.Prime 304663) := ⟨Elkies28.K28Q022.datum155.prime⟩
noncomputable def split : SplitData 304663 where
  t0 := Elkies28.K28Q022.datum155.translatedRoot
  t1 := Elkies28.K28Q022.datum156.translatedRoot
  t2 := Elkies28.K28Q022.datum157.translatedRoot
  exponent := Elkies28.K28Q022.datum155.exponent
  root0 := Elkies28.K28Q022.datum155.root
  root1 := Elkies28.K28Q022.datum156.root
  root2 := Elkies28.K28Q022.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138048)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26372, by decide⟩ ⟨26373, by decide⟩ ⟨26374, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138048) = [(26372, 2), (26373, 2), (26374, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum155 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum156 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum157 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum155 (mem131 Elkies28.K28Q022.datum155 hm0) ⟨26372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum156 (mem131 Elkies28.K28Q022.datum156 hm1) ⟨26373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum157 (mem131 Elkies28.K28Q022.datum157 hm2) ⟨26374, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138048

namespace Row138049
local instance : Fact (Nat.Prime 304781) := ⟨Elkies28.K28Q022.datum165.prime⟩
noncomputable def split : SplitData 304781 where
  t0 := Elkies28.K28Q022.datum165.translatedRoot
  t1 := Elkies28.K28Q022.datum166.translatedRoot
  t2 := Elkies28.K28Q022.datum167.translatedRoot
  exponent := Elkies28.K28Q022.datum165.exponent
  root0 := Elkies28.K28Q022.datum165.root
  root1 := Elkies28.K28Q022.datum166.root
  root2 := Elkies28.K28Q022.datum167.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138049)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26382, by decide⟩ ⟨26383, by decide⟩ ⟨26384, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138049) = [(26382, 2), (26383, 2), (26384, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum165 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum166 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum167 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum165 (mem131 Elkies28.K28Q022.datum165 hm0) ⟨26382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum166 (mem131 Elkies28.K28Q022.datum166 hm1) ⟨26383, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum167 (mem131 Elkies28.K28Q022.datum167 hm2) ⟨26384, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138049

namespace Row138050
local instance : Fact (Nat.Prime 304907) := ⟨Elkies28.K28Q022.datum171.prime⟩
noncomputable def split : SplitData 304907 where
  t0 := Elkies28.K28Q022.datum171.translatedRoot
  t1 := Elkies28.K28Q022.datum172.translatedRoot
  t2 := Elkies28.K28Q022.datum173.translatedRoot
  exponent := Elkies28.K28Q022.datum171.exponent
  root0 := Elkies28.K28Q022.datum171.root
  root1 := Elkies28.K28Q022.datum172.root
  root2 := Elkies28.K28Q022.datum173.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138050)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26388, by decide⟩ ⟨26389, by decide⟩ ⟨26390, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138050) = [(26388, 2), (26389, 2), (26390, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum171 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum172 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum173 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum171 (mem131 Elkies28.K28Q022.datum171 hm0) ⟨26388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum172 (mem131 Elkies28.K28Q022.datum172 hm1) ⟨26389, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum173 (mem131 Elkies28.K28Q022.datum173 hm2) ⟨26390, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138050

namespace Row138051
local instance : Fact (Nat.Prime 304943) := ⟨Elkies28.K28Q022.datum176.prime⟩
noncomputable def split : SplitData 304943 where
  t0 := Elkies28.K28Q022.datum176.translatedRoot
  t1 := Elkies28.K28Q022.datum177.translatedRoot
  t2 := Elkies28.K28Q022.datum178.translatedRoot
  exponent := Elkies28.K28Q022.datum176.exponent
  root0 := Elkies28.K28Q022.datum176.root
  root1 := Elkies28.K28Q022.datum177.root
  root2 := Elkies28.K28Q022.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138051)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26393, by decide⟩ ⟨26394, by decide⟩ ⟨26395, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138051) = [(26393, 2), (26394, 2), (26395, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum176 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum177 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum178 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum176 (mem131 Elkies28.K28Q022.datum176 hm0) ⟨26393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum177 (mem131 Elkies28.K28Q022.datum177 hm1) ⟨26394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum178 (mem131 Elkies28.K28Q022.datum178 hm2) ⟨26395, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138051

namespace Row138052
local instance : Fact (Nat.Prime 304961) := ⟨Elkies28.K28Q022.datum180.prime⟩
noncomputable def split : SplitData 304961 where
  t0 := Elkies28.K28Q022.datum180.translatedRoot
  t1 := Elkies28.K28Q022.datum181.translatedRoot
  t2 := Elkies28.K28Q022.datum182.translatedRoot
  exponent := Elkies28.K28Q022.datum180.exponent
  root0 := Elkies28.K28Q022.datum180.root
  root1 := Elkies28.K28Q022.datum181.root
  root2 := Elkies28.K28Q022.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138052)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26397, by decide⟩ ⟨26398, by decide⟩ ⟨26399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138052) = [(26397, 2), (26398, 2), (26399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum180 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum181 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum182 ∈ Elkies28.K28C131.rawData := by simp [Elkies28.K28C131.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum180 (mem131 Elkies28.K28Q022.datum180 hm0) ⟨26397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum181 (mem131 Elkies28.K28Q022.datum181 hm1) ⟨26398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum182 (mem131 Elkies28.K28Q022.datum182 hm2) ⟨26399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138052

namespace Row138053
local instance : Fact (Nat.Prime 305017) := ⟨Elkies28.K28Q022.datum185.prime⟩
noncomputable def split : SplitData 305017 where
  t0 := Elkies28.K28Q022.datum185.translatedRoot
  t1 := Elkies28.K28Q022.datum186.translatedRoot
  t2 := Elkies28.K28Q022.datum187.translatedRoot
  exponent := Elkies28.K28Q022.datum185.exponent
  root0 := Elkies28.K28Q022.datum185.root
  root1 := Elkies28.K28Q022.datum186.root
  root2 := Elkies28.K28Q022.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138053)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26402, by decide⟩ ⟨26403, by decide⟩ ⟨26404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138053) = [(26402, 2), (26403, 2), (26404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum185 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum186 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum187 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum185 (mem132 Elkies28.K28Q022.datum185 hm0) ⟨26402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum186 (mem132 Elkies28.K28Q022.datum186 hm1) ⟨26403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum187 (mem132 Elkies28.K28Q022.datum187 hm2) ⟨26404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138053

namespace Row138054
local instance : Fact (Nat.Prime 305069) := ⟨Elkies28.K28Q022.datum189.prime⟩
noncomputable def split : SplitData 305069 where
  t0 := Elkies28.K28Q022.datum189.translatedRoot
  t1 := Elkies28.K28Q022.datum190.translatedRoot
  t2 := Elkies28.K28Q022.datum191.translatedRoot
  exponent := Elkies28.K28Q022.datum189.exponent
  root0 := Elkies28.K28Q022.datum189.root
  root1 := Elkies28.K28Q022.datum190.root
  root2 := Elkies28.K28Q022.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138054)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26406, by decide⟩ ⟨26407, by decide⟩ ⟨26408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138054) = [(26406, 2), (26407, 2), (26408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum189 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum190 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum191 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum189 (mem132 Elkies28.K28Q022.datum189 hm0) ⟨26406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum190 (mem132 Elkies28.K28Q022.datum190 hm1) ⟨26407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum191 (mem132 Elkies28.K28Q022.datum191 hm2) ⟨26408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138054

namespace Row138055
local instance : Fact (Nat.Prime 305101) := ⟨Elkies28.K28Q022.datum192.prime⟩
noncomputable def split : SplitData 305101 where
  t0 := Elkies28.K28Q022.datum192.translatedRoot
  t1 := Elkies28.K28Q022.datum193.translatedRoot
  t2 := Elkies28.K28Q022.datum194.translatedRoot
  exponent := Elkies28.K28Q022.datum192.exponent
  root0 := Elkies28.K28Q022.datum192.root
  root1 := Elkies28.K28Q022.datum193.root
  root2 := Elkies28.K28Q022.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138055)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26409, by decide⟩ ⟨26410, by decide⟩ ⟨26411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138055) = [(26409, 2), (26410, 2), (26411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum192 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum193 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum194 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum192 (mem132 Elkies28.K28Q022.datum192 hm0) ⟨26409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum193 (mem132 Elkies28.K28Q022.datum193 hm1) ⟨26410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum194 (mem132 Elkies28.K28Q022.datum194 hm2) ⟨26411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138055

namespace Row138056
local instance : Fact (Nat.Prime 305147) := ⟨Elkies28.K28Q022.datum199.prime⟩
noncomputable def split : SplitData 305147 where
  t0 := Elkies28.K28Q022.datum199.translatedRoot
  t1 := Elkies28.K28Q022.datum200.translatedRoot
  t2 := Elkies28.K28Q022.datum201.translatedRoot
  exponent := Elkies28.K28Q022.datum199.exponent
  root0 := Elkies28.K28Q022.datum199.root
  root1 := Elkies28.K28Q022.datum200.root
  root2 := Elkies28.K28Q022.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138056)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26416, by decide⟩ ⟨26417, by decide⟩ ⟨26418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138056) = [(26416, 2), (26417, 2), (26418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum199 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum200 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum201 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum199 (mem132 Elkies28.K28Q022.datum199 hm0) ⟨26416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum200 (mem132 Elkies28.K28Q022.datum200 hm1) ⟨26417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum201 (mem132 Elkies28.K28Q022.datum201 hm2) ⟨26418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138056

namespace Row138057
local instance : Fact (Nat.Prime 305329) := ⟨Elkies28.K28Q022.datum208.prime⟩
noncomputable def split : SplitData 305329 where
  t0 := Elkies28.K28Q022.datum208.translatedRoot
  t1 := Elkies28.K28Q022.datum209.translatedRoot
  t2 := Elkies28.K28Q022.datum210.translatedRoot
  exponent := Elkies28.K28Q022.datum208.exponent
  root0 := Elkies28.K28Q022.datum208.root
  root1 := Elkies28.K28Q022.datum209.root
  root2 := Elkies28.K28Q022.datum210.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138057)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26425, by decide⟩ ⟨26426, by decide⟩ ⟨26427, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138057) = [(26425, 2), (26426, 2), (26427, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum208 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum209 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum210 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum208 (mem132 Elkies28.K28Q022.datum208 hm0) ⟨26425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum209 (mem132 Elkies28.K28Q022.datum209 hm1) ⟨26426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum210 (mem132 Elkies28.K28Q022.datum210 hm2) ⟨26427, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138057

namespace Row138058
local instance : Fact (Nat.Prime 305353) := ⟨Elkies28.K28Q022.datum212.prime⟩
noncomputable def split : SplitData 305353 where
  t0 := Elkies28.K28Q022.datum212.translatedRoot
  t1 := Elkies28.K28Q022.datum213.translatedRoot
  t2 := Elkies28.K28Q022.datum214.translatedRoot
  exponent := Elkies28.K28Q022.datum212.exponent
  root0 := Elkies28.K28Q022.datum212.root
  root1 := Elkies28.K28Q022.datum213.root
  root2 := Elkies28.K28Q022.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138058)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26429, by decide⟩ ⟨26430, by decide⟩ ⟨26431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138058) = [(26429, 2), (26430, 2), (26431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum212 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum213 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum214 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum212 (mem132 Elkies28.K28Q022.datum212 hm0) ⟨26429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum213 (mem132 Elkies28.K28Q022.datum213 hm1) ⟨26430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum214 (mem132 Elkies28.K28Q022.datum214 hm2) ⟨26431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138058

namespace Row138059
local instance : Fact (Nat.Prime 305363) := ⟨Elkies28.K28Q022.datum215.prime⟩
noncomputable def split : SplitData 305363 where
  t0 := Elkies28.K28Q022.datum215.translatedRoot
  t1 := Elkies28.K28Q022.datum216.translatedRoot
  t2 := Elkies28.K28Q022.datum217.translatedRoot
  exponent := Elkies28.K28Q022.datum215.exponent
  root0 := Elkies28.K28Q022.datum215.root
  root1 := Elkies28.K28Q022.datum216.root
  root2 := Elkies28.K28Q022.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138059)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26432, by decide⟩ ⟨26433, by decide⟩ ⟨26434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138059) = [(26432, 2), (26433, 2), (26434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum215 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum216 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum217 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum215 (mem132 Elkies28.K28Q022.datum215 hm0) ⟨26432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum216 (mem132 Elkies28.K28Q022.datum216 hm1) ⟨26433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum217 (mem132 Elkies28.K28Q022.datum217 hm2) ⟨26434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138059

namespace Row138060
local instance : Fact (Nat.Prime 305411) := ⟨Elkies28.K28Q022.datum219.prime⟩
noncomputable def split : SplitData 305411 where
  t0 := Elkies28.K28Q022.datum219.translatedRoot
  t1 := Elkies28.K28Q022.datum220.translatedRoot
  t2 := Elkies28.K28Q022.datum221.translatedRoot
  exponent := Elkies28.K28Q022.datum219.exponent
  root0 := Elkies28.K28Q022.datum219.root
  root1 := Elkies28.K28Q022.datum220.root
  root2 := Elkies28.K28Q022.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138060)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26436, by decide⟩ ⟨26437, by decide⟩ ⟨26438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138060) = [(26436, 2), (26437, 2), (26438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum219 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum220 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum221 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum219 (mem132 Elkies28.K28Q022.datum219 hm0) ⟨26436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum220 (mem132 Elkies28.K28Q022.datum220 hm1) ⟨26437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum221 (mem132 Elkies28.K28Q022.datum221 hm2) ⟨26438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138060

namespace Row138061
local instance : Fact (Nat.Prime 305419) := ⟨Elkies28.K28Q022.datum223.prime⟩
noncomputable def split : SplitData 305419 where
  t0 := Elkies28.K28Q022.datum223.translatedRoot
  t1 := Elkies28.K28Q022.datum224.translatedRoot
  t2 := Elkies28.K28Q022.datum225.translatedRoot
  exponent := Elkies28.K28Q022.datum223.exponent
  root0 := Elkies28.K28Q022.datum223.root
  root1 := Elkies28.K28Q022.datum224.root
  root2 := Elkies28.K28Q022.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138061)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26440, by decide⟩ ⟨26441, by decide⟩ ⟨26442, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138061) = [(26440, 2), (26441, 2), (26442, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum223 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum224 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum225 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum223 (mem132 Elkies28.K28Q022.datum223 hm0) ⟨26440, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum224 (mem132 Elkies28.K28Q022.datum224 hm1) ⟨26441, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum225 (mem132 Elkies28.K28Q022.datum225 hm2) ⟨26442, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138061

namespace Row138062
local instance : Fact (Nat.Prime 305483) := ⟨Elkies28.K28Q022.datum229.prime⟩
noncomputable def split : SplitData 305483 where
  t0 := Elkies28.K28Q022.datum229.translatedRoot
  t1 := Elkies28.K28Q022.datum230.translatedRoot
  t2 := Elkies28.K28Q022.datum231.translatedRoot
  exponent := Elkies28.K28Q022.datum229.exponent
  root0 := Elkies28.K28Q022.datum229.root
  root1 := Elkies28.K28Q022.datum230.root
  root2 := Elkies28.K28Q022.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138062)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26446, by decide⟩ ⟨26447, by decide⟩ ⟨26448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138062) = [(26446, 2), (26447, 2), (26448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum229 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum230 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum231 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum229 (mem132 Elkies28.K28Q022.datum229 hm0) ⟨26446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum230 (mem132 Elkies28.K28Q022.datum230 hm1) ⟨26447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum231 (mem132 Elkies28.K28Q022.datum231 hm2) ⟨26448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138062

namespace Row138063
local instance : Fact (Nat.Prime 305533) := ⟨Elkies28.K28Q022.datum234.prime⟩
noncomputable def split : SplitData 305533 where
  t0 := Elkies28.K28Q022.datum234.translatedRoot
  t1 := Elkies28.K28Q022.datum235.translatedRoot
  t2 := Elkies28.K28Q022.datum236.translatedRoot
  exponent := Elkies28.K28Q022.datum234.exponent
  root0 := Elkies28.K28Q022.datum234.root
  root1 := Elkies28.K28Q022.datum235.root
  root2 := Elkies28.K28Q022.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138063)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26451, by decide⟩ ⟨26452, by decide⟩ ⟨26453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138063) = [(26451, 2), (26452, 2), (26453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum234 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum235 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum236 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum234 (mem132 Elkies28.K28Q022.datum234 hm0) ⟨26451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum235 (mem132 Elkies28.K28Q022.datum235 hm1) ⟨26452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum236 (mem132 Elkies28.K28Q022.datum236 hm2) ⟨26453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138063

namespace Row138064
local instance : Fact (Nat.Prime 305749) := ⟨Elkies28.K28Q022.datum244.prime⟩
noncomputable def split : SplitData 305749 where
  t0 := Elkies28.K28Q022.datum244.translatedRoot
  t1 := Elkies28.K28Q022.datum245.translatedRoot
  t2 := Elkies28.K28Q022.datum246.translatedRoot
  exponent := Elkies28.K28Q022.datum244.exponent
  root0 := Elkies28.K28Q022.datum244.root
  root1 := Elkies28.K28Q022.datum245.root
  root2 := Elkies28.K28Q022.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138064)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26461, by decide⟩ ⟨26462, by decide⟩ ⟨26463, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138064) = [(26461, 2), (26462, 2), (26463, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum244 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum245 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum246 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum244 (mem132 Elkies28.K28Q022.datum244 hm0) ⟨26461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum245 (mem132 Elkies28.K28Q022.datum245 hm1) ⟨26462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum246 (mem132 Elkies28.K28Q022.datum246 hm2) ⟨26463, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138064

namespace Row138065
local instance : Fact (Nat.Prime 305857) := ⟨Elkies28.K28Q022.datum249.prime⟩
noncomputable def split : SplitData 305857 where
  t0 := Elkies28.K28Q022.datum249.translatedRoot
  t1 := Elkies28.K28Q022.datum250.translatedRoot
  t2 := Elkies28.K28Q022.datum251.translatedRoot
  exponent := Elkies28.K28Q022.datum249.exponent
  root0 := Elkies28.K28Q022.datum249.root
  root1 := Elkies28.K28Q022.datum250.root
  root2 := Elkies28.K28Q022.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138065)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26466, by decide⟩ ⟨26467, by decide⟩ ⟨26468, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138065) = [(26466, 2), (26467, 2), (26468, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum249 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum250 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum251 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum249 (mem132 Elkies28.K28Q022.datum249 hm0) ⟨26466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum250 (mem132 Elkies28.K28Q022.datum250 hm1) ⟨26467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum251 (mem132 Elkies28.K28Q022.datum251 hm2) ⟨26468, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138065

namespace Row138066
local instance : Fact (Nat.Prime 306133) := ⟨Elkies28.K28Q022.datum258.prime⟩
noncomputable def split : SplitData 306133 where
  t0 := Elkies28.K28Q022.datum258.translatedRoot
  t1 := Elkies28.K28Q022.datum259.translatedRoot
  t2 := Elkies28.K28Q022.datum260.translatedRoot
  exponent := Elkies28.K28Q022.datum258.exponent
  root0 := Elkies28.K28Q022.datum258.root
  root1 := Elkies28.K28Q022.datum259.root
  root2 := Elkies28.K28Q022.datum260.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138066)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26475, by decide⟩ ⟨26476, by decide⟩ ⟨26477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138066) = [(26475, 2), (26476, 2), (26477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum258 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum259 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum260 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum258 (mem132 Elkies28.K28Q022.datum258 hm0) ⟨26475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum259 (mem132 Elkies28.K28Q022.datum259 hm1) ⟨26476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum260 (mem132 Elkies28.K28Q022.datum260 hm2) ⟨26477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138066

namespace Row138067
local instance : Fact (Nat.Prime 306191) := ⟨Elkies28.K28Q022.datum264.prime⟩
noncomputable def split : SplitData 306191 where
  t0 := Elkies28.K28Q022.datum264.translatedRoot
  t1 := Elkies28.K28Q022.datum265.translatedRoot
  t2 := Elkies28.K28Q022.datum266.translatedRoot
  exponent := Elkies28.K28Q022.datum264.exponent
  root0 := Elkies28.K28Q022.datum264.root
  root1 := Elkies28.K28Q022.datum265.root
  root2 := Elkies28.K28Q022.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138067)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26481, by decide⟩ ⟨26482, by decide⟩ ⟨26483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138067) = [(26481, 2), (26482, 2), (26483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum264 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum265 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum266 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum264 (mem132 Elkies28.K28Q022.datum264 hm0) ⟨26481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum265 (mem132 Elkies28.K28Q022.datum265 hm1) ⟨26482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum266 (mem132 Elkies28.K28Q022.datum266 hm2) ⟨26483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138067

namespace Row138068
local instance : Fact (Nat.Prime 306259) := ⟨Elkies28.K28Q022.datum271.prime⟩
noncomputable def split : SplitData 306259 where
  t0 := Elkies28.K28Q022.datum271.translatedRoot
  t1 := Elkies28.K28Q022.datum272.translatedRoot
  t2 := Elkies28.K28Q022.datum273.translatedRoot
  exponent := Elkies28.K28Q022.datum271.exponent
  root0 := Elkies28.K28Q022.datum271.root
  root1 := Elkies28.K28Q022.datum272.root
  root2 := Elkies28.K28Q022.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138068)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26488, by decide⟩ ⟨26489, by decide⟩ ⟨26490, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138068) = [(26488, 2), (26489, 2), (26490, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum271 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum272 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum273 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum271 (mem132 Elkies28.K28Q022.datum271 hm0) ⟨26488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum272 (mem132 Elkies28.K28Q022.datum272 hm1) ⟨26489, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum273 (mem132 Elkies28.K28Q022.datum273 hm2) ⟨26490, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138068

namespace Row138069
local instance : Fact (Nat.Prime 306419) := ⟨Elkies28.K28Q022.datum283.prime⟩
noncomputable def split : SplitData 306419 where
  t0 := Elkies28.K28Q022.datum283.translatedRoot
  t1 := Elkies28.K28Q022.datum284.translatedRoot
  t2 := Elkies28.K28Q022.datum285.translatedRoot
  exponent := Elkies28.K28Q022.datum283.exponent
  root0 := Elkies28.K28Q022.datum283.root
  root1 := Elkies28.K28Q022.datum284.root
  root2 := Elkies28.K28Q022.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138069)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26500, by decide⟩ ⟨26501, by decide⟩ ⟨26502, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138069) = [(26500, 2), (26501, 2), (26502, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum283 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum284 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum285 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum283 (mem132 Elkies28.K28Q022.datum283 hm0) ⟨26500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum284 (mem132 Elkies28.K28Q022.datum284 hm1) ⟨26501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum285 (mem132 Elkies28.K28Q022.datum285 hm2) ⟨26502, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138069

namespace Row138070
local instance : Fact (Nat.Prime 306503) := ⟨Elkies28.K28Q022.datum289.prime⟩
noncomputable def split : SplitData 306503 where
  t0 := Elkies28.K28Q022.datum289.translatedRoot
  t1 := Elkies28.K28Q022.datum290.translatedRoot
  t2 := Elkies28.K28Q022.datum291.translatedRoot
  exponent := Elkies28.K28Q022.datum289.exponent
  root0 := Elkies28.K28Q022.datum289.root
  root1 := Elkies28.K28Q022.datum290.root
  root2 := Elkies28.K28Q022.datum291.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138070)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26506, by decide⟩ ⟨26507, by decide⟩ ⟨26508, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138070) = [(26506, 2), (26507, 2), (26508, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum289 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum290 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum291 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum289 (mem132 Elkies28.K28Q022.datum289 hm0) ⟨26506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum290 (mem132 Elkies28.K28Q022.datum290 hm1) ⟨26507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum291 (mem132 Elkies28.K28Q022.datum291 hm2) ⟨26508, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138070

namespace Row138071
local instance : Fact (Nat.Prime 306763) := ⟨Elkies28.K28Q022.datum301.prime⟩
noncomputable def split : SplitData 306763 where
  t0 := Elkies28.K28Q022.datum301.translatedRoot
  t1 := Elkies28.K28Q022.datum302.translatedRoot
  t2 := Elkies28.K28Q022.datum303.translatedRoot
  exponent := Elkies28.K28Q022.datum301.exponent
  root0 := Elkies28.K28Q022.datum301.root
  root1 := Elkies28.K28Q022.datum302.root
  root2 := Elkies28.K28Q022.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138071)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26518, by decide⟩ ⟨26519, by decide⟩ ⟨26520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138071) = [(26518, 2), (26519, 2), (26520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum301 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum302 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum303 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum301 (mem132 Elkies28.K28Q022.datum301 hm0) ⟨26518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum302 (mem132 Elkies28.K28Q022.datum302 hm1) ⟨26519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum303 (mem132 Elkies28.K28Q022.datum303 hm2) ⟨26520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138071

namespace Row138072
local instance : Fact (Nat.Prime 306847) := ⟨Elkies28.K28Q022.datum308.prime⟩
noncomputable def split : SplitData 306847 where
  t0 := Elkies28.K28Q022.datum308.translatedRoot
  t1 := Elkies28.K28Q022.datum309.translatedRoot
  t2 := Elkies28.K28Q022.datum310.translatedRoot
  exponent := Elkies28.K28Q022.datum308.exponent
  root0 := Elkies28.K28Q022.datum308.root
  root1 := Elkies28.K28Q022.datum309.root
  root2 := Elkies28.K28Q022.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138072)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26525, by decide⟩ ⟨26526, by decide⟩ ⟨26527, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138072) = [(26525, 2), (26526, 2), (26527, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum308 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum309 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum310 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum308 (mem132 Elkies28.K28Q022.datum308 hm0) ⟨26525, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum309 (mem132 Elkies28.K28Q022.datum309 hm1) ⟨26526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum310 (mem132 Elkies28.K28Q022.datum310 hm2) ⟨26527, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138072

namespace Row138073
local instance : Fact (Nat.Prime 306919) := ⟨Elkies28.K28Q022.datum317.prime⟩
noncomputable def split : SplitData 306919 where
  t0 := Elkies28.K28Q022.datum317.translatedRoot
  t1 := Elkies28.K28Q022.datum318.translatedRoot
  t2 := Elkies28.K28Q022.datum319.translatedRoot
  exponent := Elkies28.K28Q022.datum317.exponent
  root0 := Elkies28.K28Q022.datum317.root
  root1 := Elkies28.K28Q022.datum318.root
  root2 := Elkies28.K28Q022.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138073)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26534, by decide⟩ ⟨26535, by decide⟩ ⟨26536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138073) = [(26534, 2), (26535, 2), (26536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum317 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum318 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum319 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum317 (mem132 Elkies28.K28Q022.datum317 hm0) ⟨26534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum318 (mem132 Elkies28.K28Q022.datum318 hm1) ⟨26535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum319 (mem132 Elkies28.K28Q022.datum319 hm2) ⟨26536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138073

namespace Row138074
local instance : Fact (Nat.Prime 306953) := ⟨Elkies28.K28Q022.datum323.prime⟩
noncomputable def split : SplitData 306953 where
  t0 := Elkies28.K28Q022.datum323.translatedRoot
  t1 := Elkies28.K28Q022.datum324.translatedRoot
  t2 := Elkies28.K28Q022.datum325.translatedRoot
  exponent := Elkies28.K28Q022.datum323.exponent
  root0 := Elkies28.K28Q022.datum323.root
  root1 := Elkies28.K28Q022.datum324.root
  root2 := Elkies28.K28Q022.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138074)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26540, by decide⟩ ⟨26541, by decide⟩ ⟨26542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138074) = [(26540, 2), (26541, 2), (26542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum323 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum324 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum325 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum323 (mem132 Elkies28.K28Q022.datum323 hm0) ⟨26540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum324 (mem132 Elkies28.K28Q022.datum324 hm1) ⟨26541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum325 (mem132 Elkies28.K28Q022.datum325 hm2) ⟨26542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138074

namespace Row138075
local instance : Fact (Nat.Prime 307033) := ⟨Elkies28.K28Q022.datum329.prime⟩
noncomputable def split : SplitData 307033 where
  t0 := Elkies28.K28Q022.datum329.translatedRoot
  t1 := Elkies28.K28Q022.datum330.translatedRoot
  t2 := Elkies28.K28Q022.datum331.translatedRoot
  exponent := Elkies28.K28Q022.datum329.exponent
  root0 := Elkies28.K28Q022.datum329.root
  root1 := Elkies28.K28Q022.datum330.root
  root2 := Elkies28.K28Q022.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138075)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26546, by decide⟩ ⟨26547, by decide⟩ ⟨26548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138075) = [(26546, 2), (26547, 2), (26548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum329 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum330 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum331 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum329 (mem132 Elkies28.K28Q022.datum329 hm0) ⟨26546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum330 (mem132 Elkies28.K28Q022.datum330 hm1) ⟨26547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum331 (mem132 Elkies28.K28Q022.datum331 hm2) ⟨26548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138075

namespace Row138076
local instance : Fact (Nat.Prime 307067) := ⟨Elkies28.K28Q022.datum332.prime⟩
noncomputable def split : SplitData 307067 where
  t0 := Elkies28.K28Q022.datum332.translatedRoot
  t1 := Elkies28.K28Q022.datum333.translatedRoot
  t2 := Elkies28.K28Q022.datum334.translatedRoot
  exponent := Elkies28.K28Q022.datum332.exponent
  root0 := Elkies28.K28Q022.datum332.root
  root1 := Elkies28.K28Q022.datum333.root
  root2 := Elkies28.K28Q022.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138076)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26549, by decide⟩ ⟨26550, by decide⟩ ⟨26551, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138076) = [(26549, 2), (26550, 2), (26551, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum332 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum333 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum334 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum332 (mem132 Elkies28.K28Q022.datum332 hm0) ⟨26549, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum333 (mem132 Elkies28.K28Q022.datum333 hm1) ⟨26550, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum334 (mem132 Elkies28.K28Q022.datum334 hm2) ⟨26551, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138076

namespace Row138077
local instance : Fact (Nat.Prime 307091) := ⟨Elkies28.K28Q022.datum335.prime⟩
noncomputable def split : SplitData 307091 where
  t0 := Elkies28.K28Q022.datum335.translatedRoot
  t1 := Elkies28.K28Q022.datum336.translatedRoot
  t2 := Elkies28.K28Q022.datum337.translatedRoot
  exponent := Elkies28.K28Q022.datum335.exponent
  root0 := Elkies28.K28Q022.datum335.root
  root1 := Elkies28.K28Q022.datum336.root
  root2 := Elkies28.K28Q022.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138077)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26552, by decide⟩ ⟨26553, by decide⟩ ⟨26554, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138077) = [(26552, 2), (26553, 2), (26554, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum335 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum336 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum337 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum335 (mem132 Elkies28.K28Q022.datum335 hm0) ⟨26552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum336 (mem132 Elkies28.K28Q022.datum336 hm1) ⟨26553, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum337 (mem132 Elkies28.K28Q022.datum337 hm2) ⟨26554, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138077

namespace Row138078
local instance : Fact (Nat.Prime 307093) := ⟨Elkies28.K28Q022.datum338.prime⟩
noncomputable def split : SplitData 307093 where
  t0 := Elkies28.K28Q022.datum338.translatedRoot
  t1 := Elkies28.K28Q022.datum339.translatedRoot
  t2 := Elkies28.K28Q022.datum340.translatedRoot
  exponent := Elkies28.K28Q022.datum338.exponent
  root0 := Elkies28.K28Q022.datum338.root
  root1 := Elkies28.K28Q022.datum339.root
  root2 := Elkies28.K28Q022.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138078)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26555, by decide⟩ ⟨26556, by decide⟩ ⟨26557, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138078) = [(26555, 2), (26556, 2), (26557, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum338 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum339 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum340 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum338 (mem132 Elkies28.K28Q022.datum338 hm0) ⟨26555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum339 (mem132 Elkies28.K28Q022.datum339 hm1) ⟨26556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum340 (mem132 Elkies28.K28Q022.datum340 hm2) ⟨26557, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138078

namespace Row138079
local instance : Fact (Nat.Prime 307121) := ⟨Elkies28.K28Q022.datum341.prime⟩
noncomputable def split : SplitData 307121 where
  t0 := Elkies28.K28Q022.datum341.translatedRoot
  t1 := Elkies28.K28Q022.datum342.translatedRoot
  t2 := Elkies28.K28Q022.datum343.translatedRoot
  exponent := Elkies28.K28Q022.datum341.exponent
  root0 := Elkies28.K28Q022.datum341.root
  root1 := Elkies28.K28Q022.datum342.root
  root2 := Elkies28.K28Q022.datum343.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138079)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26558, by decide⟩ ⟨26559, by decide⟩ ⟨26560, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138079) = [(26558, 2), (26559, 2), (26560, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum341 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum342 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum343 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum341 (mem132 Elkies28.K28Q022.datum341 hm0) ⟨26558, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum342 (mem132 Elkies28.K28Q022.datum342 hm1) ⟨26559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum343 (mem132 Elkies28.K28Q022.datum343 hm2) ⟨26560, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138079

namespace Row138080
local instance : Fact (Nat.Prime 307129) := ⟨Elkies28.K28Q022.datum344.prime⟩
noncomputable def split : SplitData 307129 where
  t0 := Elkies28.K28Q022.datum344.translatedRoot
  t1 := Elkies28.K28Q022.datum345.translatedRoot
  t2 := Elkies28.K28Q022.datum346.translatedRoot
  exponent := Elkies28.K28Q022.datum344.exponent
  root0 := Elkies28.K28Q022.datum344.root
  root1 := Elkies28.K28Q022.datum345.root
  root2 := Elkies28.K28Q022.datum346.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138080)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26561, by decide⟩ ⟨26562, by decide⟩ ⟨26563, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138080) = [(26561, 2), (26562, 2), (26563, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum344 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum345 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum346 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum344 (mem132 Elkies28.K28Q022.datum344 hm0) ⟨26561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum345 (mem132 Elkies28.K28Q022.datum345 hm1) ⟨26562, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum346 (mem132 Elkies28.K28Q022.datum346 hm2) ⟨26563, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138080

namespace Row138081
local instance : Fact (Nat.Prime 307187) := ⟨Elkies28.K28Q022.datum350.prime⟩
noncomputable def split : SplitData 307187 where
  t0 := Elkies28.K28Q022.datum350.translatedRoot
  t1 := Elkies28.K28Q022.datum351.translatedRoot
  t2 := Elkies28.K28Q022.datum352.translatedRoot
  exponent := Elkies28.K28Q022.datum350.exponent
  root0 := Elkies28.K28Q022.datum350.root
  root1 := Elkies28.K28Q022.datum351.root
  root2 := Elkies28.K28Q022.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138081)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26567, by decide⟩ ⟨26568, by decide⟩ ⟨26569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138081) = [(26567, 2), (26568, 2), (26569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum350 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum351 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum352 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum350 (mem132 Elkies28.K28Q022.datum350 hm0) ⟨26567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum351 (mem132 Elkies28.K28Q022.datum351 hm1) ⟨26568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum352 (mem132 Elkies28.K28Q022.datum352 hm2) ⟨26569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138081

namespace Row138082
local instance : Fact (Nat.Prime 307367) := ⟨Elkies28.K28Q022.datum362.prime⟩
noncomputable def split : SplitData 307367 where
  t0 := Elkies28.K28Q022.datum362.translatedRoot
  t1 := Elkies28.K28Q022.datum363.translatedRoot
  t2 := Elkies28.K28Q022.datum364.translatedRoot
  exponent := Elkies28.K28Q022.datum362.exponent
  root0 := Elkies28.K28Q022.datum362.root
  root1 := Elkies28.K28Q022.datum363.root
  root2 := Elkies28.K28Q022.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138082)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26579, by decide⟩ ⟨26580, by decide⟩ ⟨26581, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138082) = [(26579, 2), (26580, 2), (26581, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum362 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum363 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum364 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum362 (mem132 Elkies28.K28Q022.datum362 hm0) ⟨26579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum363 (mem132 Elkies28.K28Q022.datum363 hm1) ⟨26580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum364 (mem132 Elkies28.K28Q022.datum364 hm2) ⟨26581, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138082

namespace Row138083
local instance : Fact (Nat.Prime 307537) := ⟨Elkies28.K28Q022.datum373.prime⟩
noncomputable def split : SplitData 307537 where
  t0 := Elkies28.K28Q022.datum373.translatedRoot
  t1 := Elkies28.K28Q022.datum374.translatedRoot
  t2 := Elkies28.K28Q022.datum375.translatedRoot
  exponent := Elkies28.K28Q022.datum373.exponent
  root0 := Elkies28.K28Q022.datum373.root
  root1 := Elkies28.K28Q022.datum374.root
  root2 := Elkies28.K28Q022.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138083)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26590, by decide⟩ ⟨26591, by decide⟩ ⟨26592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138083) = [(26590, 2), (26591, 2), (26592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum373 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum374 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum375 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum373 (mem132 Elkies28.K28Q022.datum373 hm0) ⟨26590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum374 (mem132 Elkies28.K28Q022.datum374 hm1) ⟨26591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum375 (mem132 Elkies28.K28Q022.datum375 hm2) ⟨26592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138083

namespace Row138084
local instance : Fact (Nat.Prime 307589) := ⟨Elkies28.K28Q022.datum378.prime⟩
noncomputable def split : SplitData 307589 where
  t0 := Elkies28.K28Q022.datum378.translatedRoot
  t1 := Elkies28.K28Q022.datum379.translatedRoot
  t2 := Elkies28.K28Q022.datum380.translatedRoot
  exponent := Elkies28.K28Q022.datum378.exponent
  root0 := Elkies28.K28Q022.datum378.root
  root1 := Elkies28.K28Q022.datum379.root
  root2 := Elkies28.K28Q022.datum380.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138084)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26595, by decide⟩ ⟨26596, by decide⟩ ⟨26597, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138084) = [(26595, 2), (26596, 2), (26597, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum378 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum379 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum380 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum378 (mem132 Elkies28.K28Q022.datum378 hm0) ⟨26595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum379 (mem132 Elkies28.K28Q022.datum379 hm1) ⟨26596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum380 (mem132 Elkies28.K28Q022.datum380 hm2) ⟨26597, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138084

namespace Row138085
local instance : Fact (Nat.Prime 307633) := ⟨Elkies28.K28Q022.datum381.prime⟩
noncomputable def split : SplitData 307633 where
  t0 := Elkies28.K28Q022.datum381.translatedRoot
  t1 := Elkies28.K28Q022.datum382.translatedRoot
  t2 := Elkies28.K28Q022.datum383.translatedRoot
  exponent := Elkies28.K28Q022.datum381.exponent
  root0 := Elkies28.K28Q022.datum381.root
  root1 := Elkies28.K28Q022.datum382.root
  root2 := Elkies28.K28Q022.datum383.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138085)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26598, by decide⟩ ⟨26599, by decide⟩ ⟨26600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138085) = [(26598, 2), (26599, 2), (26600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum381 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum382 ∈ Elkies28.K28C132.rawData := by simp [Elkies28.K28C132.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum383 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum381 (mem132 Elkies28.K28Q022.datum381 hm0) ⟨26598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum382 (mem132 Elkies28.K28Q022.datum382 hm1) ⟨26599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum383 (mem133 Elkies28.K28Q022.datum383 hm2) ⟨26600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138085

namespace Row138086
local instance : Fact (Nat.Prime 307711) := ⟨Elkies28.K28Q022.datum387.prime⟩
noncomputable def split : SplitData 307711 where
  t0 := Elkies28.K28Q022.datum387.translatedRoot
  t1 := Elkies28.K28Q022.datum388.translatedRoot
  t2 := Elkies28.K28Q022.datum389.translatedRoot
  exponent := Elkies28.K28Q022.datum387.exponent
  root0 := Elkies28.K28Q022.datum387.root
  root1 := Elkies28.K28Q022.datum388.root
  root2 := Elkies28.K28Q022.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138086)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26604, by decide⟩ ⟨26605, by decide⟩ ⟨26606, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138086) = [(26604, 2), (26605, 2), (26606, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum387 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum388 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum389 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum387 (mem133 Elkies28.K28Q022.datum387 hm0) ⟨26604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum388 (mem133 Elkies28.K28Q022.datum388 hm1) ⟨26605, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum389 (mem133 Elkies28.K28Q022.datum389 hm2) ⟨26606, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138086

namespace Row138087
local instance : Fact (Nat.Prime 307817) := ⟨Elkies28.K28Q022.datum391.prime⟩
noncomputable def split : SplitData 307817 where
  t0 := Elkies28.K28Q022.datum391.translatedRoot
  t1 := Elkies28.K28Q022.datum392.translatedRoot
  t2 := Elkies28.K28Q022.datum393.translatedRoot
  exponent := Elkies28.K28Q022.datum391.exponent
  root0 := Elkies28.K28Q022.datum391.root
  root1 := Elkies28.K28Q022.datum392.root
  root2 := Elkies28.K28Q022.datum393.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138087)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26608, by decide⟩ ⟨26609, by decide⟩ ⟨26610, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138087) = [(26608, 2), (26609, 2), (26610, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum391 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum392 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum393 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum391 (mem133 Elkies28.K28Q022.datum391 hm0) ⟨26608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum392 (mem133 Elkies28.K28Q022.datum392 hm1) ⟨26609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum393 (mem133 Elkies28.K28Q022.datum393 hm2) ⟨26610, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138087

namespace Row138088
local instance : Fact (Nat.Prime 307871) := ⟨Elkies28.K28Q022.datum397.prime⟩
noncomputable def split : SplitData 307871 where
  t0 := Elkies28.K28Q022.datum397.translatedRoot
  t1 := Elkies28.K28Q022.datum398.translatedRoot
  t2 := Elkies28.K28Q022.datum399.translatedRoot
  exponent := Elkies28.K28Q022.datum397.exponent
  root0 := Elkies28.K28Q022.datum397.root
  root1 := Elkies28.K28Q022.datum398.root
  root2 := Elkies28.K28Q022.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138088)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26614, by decide⟩ ⟨26615, by decide⟩ ⟨26616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138088) = [(26614, 2), (26615, 2), (26616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum397 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum398 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q022.datum399 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q022.datum397 (mem133 Elkies28.K28Q022.datum397 hm0) ⟨26614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum398 (mem133 Elkies28.K28Q022.datum398 hm1) ⟨26615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q022.datum399 (mem133 Elkies28.K28Q022.datum399 hm2) ⟨26616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138088

namespace Row138089
local instance : Fact (Nat.Prime 307891) := ⟨Elkies28.K28Q023.datum001.prime⟩
noncomputable def split : SplitData 307891 where
  t0 := Elkies28.K28Q023.datum001.translatedRoot
  t1 := Elkies28.K28Q023.datum002.translatedRoot
  t2 := Elkies28.K28Q023.datum003.translatedRoot
  exponent := Elkies28.K28Q023.datum001.exponent
  root0 := Elkies28.K28Q023.datum001.root
  root1 := Elkies28.K28Q023.datum002.root
  root2 := Elkies28.K28Q023.datum003.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138089)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26618, by decide⟩ ⟨26619, by decide⟩ ⟨26620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138089) = [(26618, 2), (26619, 2), (26620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum001 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum002 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum003 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum001 (mem133 Elkies28.K28Q023.datum001 hm0) ⟨26618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum002 (mem133 Elkies28.K28Q023.datum002 hm1) ⟨26619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum003 (mem133 Elkies28.K28Q023.datum003 hm2) ⟨26620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138089

namespace Row138090
local instance : Fact (Nat.Prime 307919) := ⟨Elkies28.K28Q023.datum004.prime⟩
noncomputable def split : SplitData 307919 where
  t0 := Elkies28.K28Q023.datum004.translatedRoot
  t1 := Elkies28.K28Q023.datum005.translatedRoot
  t2 := Elkies28.K28Q023.datum006.translatedRoot
  exponent := Elkies28.K28Q023.datum004.exponent
  root0 := Elkies28.K28Q023.datum004.root
  root1 := Elkies28.K28Q023.datum005.root
  root2 := Elkies28.K28Q023.datum006.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138090)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26621, by decide⟩ ⟨26622, by decide⟩ ⟨26623, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138090) = [(26621, 2), (26622, 2), (26623, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum004 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum005 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum006 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum004 (mem133 Elkies28.K28Q023.datum004 hm0) ⟨26621, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum005 (mem133 Elkies28.K28Q023.datum005 hm1) ⟨26622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum006 (mem133 Elkies28.K28Q023.datum006 hm2) ⟨26623, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138090

namespace Row138091
local instance : Fact (Nat.Prime 307969) := ⟨Elkies28.K28Q023.datum007.prime⟩
noncomputable def split : SplitData 307969 where
  t0 := Elkies28.K28Q023.datum007.translatedRoot
  t1 := Elkies28.K28Q023.datum008.translatedRoot
  t2 := Elkies28.K28Q023.datum009.translatedRoot
  exponent := Elkies28.K28Q023.datum007.exponent
  root0 := Elkies28.K28Q023.datum007.root
  root1 := Elkies28.K28Q023.datum008.root
  root2 := Elkies28.K28Q023.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138091)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26624, by decide⟩ ⟨26625, by decide⟩ ⟨26626, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138091) = [(26624, 2), (26625, 2), (26626, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum007 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum008 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum009 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum007 (mem133 Elkies28.K28Q023.datum007 hm0) ⟨26624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum008 (mem133 Elkies28.K28Q023.datum008 hm1) ⟨26625, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum009 (mem133 Elkies28.K28Q023.datum009 hm2) ⟨26626, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138091

namespace Row138092
local instance : Fact (Nat.Prime 308219) := ⟨Elkies28.K28Q023.datum021.prime⟩
noncomputable def split : SplitData 308219 where
  t0 := Elkies28.K28Q023.datum021.translatedRoot
  t1 := Elkies28.K28Q023.datum022.translatedRoot
  t2 := Elkies28.K28Q023.datum023.translatedRoot
  exponent := Elkies28.K28Q023.datum021.exponent
  root0 := Elkies28.K28Q023.datum021.root
  root1 := Elkies28.K28Q023.datum022.root
  root2 := Elkies28.K28Q023.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138092)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26638, by decide⟩ ⟨26639, by decide⟩ ⟨26640, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138092) = [(26638, 2), (26639, 2), (26640, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum021 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum022 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum023 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum021 (mem133 Elkies28.K28Q023.datum021 hm0) ⟨26638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum022 (mem133 Elkies28.K28Q023.datum022 hm1) ⟨26639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum023 (mem133 Elkies28.K28Q023.datum023 hm2) ⟨26640, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138092

namespace Row138093
local instance : Fact (Nat.Prime 308249) := ⟨Elkies28.K28Q023.datum024.prime⟩
noncomputable def split : SplitData 308249 where
  t0 := Elkies28.K28Q023.datum024.translatedRoot
  t1 := Elkies28.K28Q023.datum025.translatedRoot
  t2 := Elkies28.K28Q023.datum026.translatedRoot
  exponent := Elkies28.K28Q023.datum024.exponent
  root0 := Elkies28.K28Q023.datum024.root
  root1 := Elkies28.K28Q023.datum025.root
  root2 := Elkies28.K28Q023.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138093)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26641, by decide⟩ ⟨26642, by decide⟩ ⟨26643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138093) = [(26641, 2), (26642, 2), (26643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum024 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum025 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum026 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum024 (mem133 Elkies28.K28Q023.datum024 hm0) ⟨26641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum025 (mem133 Elkies28.K28Q023.datum025 hm1) ⟨26642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum026 (mem133 Elkies28.K28Q023.datum026 hm2) ⟨26643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138093

namespace Row138094
local instance : Fact (Nat.Prime 308309) := ⟨Elkies28.K28Q023.datum030.prime⟩
noncomputable def split : SplitData 308309 where
  t0 := Elkies28.K28Q023.datum030.translatedRoot
  t1 := Elkies28.K28Q023.datum031.translatedRoot
  t2 := Elkies28.K28Q023.datum032.translatedRoot
  exponent := Elkies28.K28Q023.datum030.exponent
  root0 := Elkies28.K28Q023.datum030.root
  root1 := Elkies28.K28Q023.datum031.root
  root2 := Elkies28.K28Q023.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138094)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26647, by decide⟩ ⟨26648, by decide⟩ ⟨26649, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138094) = [(26647, 2), (26648, 2), (26649, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum030 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum031 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum032 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum030 (mem133 Elkies28.K28Q023.datum030 hm0) ⟨26647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum031 (mem133 Elkies28.K28Q023.datum031 hm1) ⟨26648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum032 (mem133 Elkies28.K28Q023.datum032 hm2) ⟨26649, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138094

namespace Row138095
local instance : Fact (Nat.Prime 308327) := ⟨Elkies28.K28Q023.datum034.prime⟩
noncomputable def split : SplitData 308327 where
  t0 := Elkies28.K28Q023.datum034.translatedRoot
  t1 := Elkies28.K28Q023.datum035.translatedRoot
  t2 := Elkies28.K28Q023.datum036.translatedRoot
  exponent := Elkies28.K28Q023.datum034.exponent
  root0 := Elkies28.K28Q023.datum034.root
  root1 := Elkies28.K28Q023.datum035.root
  root2 := Elkies28.K28Q023.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138095)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26651, by decide⟩ ⟨26652, by decide⟩ ⟨26653, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138095) = [(26651, 2), (26652, 2), (26653, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum034 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum035 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum036 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum034 (mem133 Elkies28.K28Q023.datum034 hm0) ⟨26651, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum035 (mem133 Elkies28.K28Q023.datum035 hm1) ⟨26652, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum036 (mem133 Elkies28.K28Q023.datum036 hm2) ⟨26653, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138095

namespace Row138096
local instance : Fact (Nat.Prime 308333) := ⟨Elkies28.K28Q023.datum037.prime⟩
noncomputable def split : SplitData 308333 where
  t0 := Elkies28.K28Q023.datum037.translatedRoot
  t1 := Elkies28.K28Q023.datum038.translatedRoot
  t2 := Elkies28.K28Q023.datum039.translatedRoot
  exponent := Elkies28.K28Q023.datum037.exponent
  root0 := Elkies28.K28Q023.datum037.root
  root1 := Elkies28.K28Q023.datum038.root
  root2 := Elkies28.K28Q023.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138096)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26654, by decide⟩ ⟨26655, by decide⟩ ⟨26656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138096) = [(26654, 2), (26655, 2), (26656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum037 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum038 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum039 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum037 (mem133 Elkies28.K28Q023.datum037 hm0) ⟨26654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum038 (mem133 Elkies28.K28Q023.datum038 hm1) ⟨26655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum039 (mem133 Elkies28.K28Q023.datum039 hm2) ⟨26656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138096

namespace Row138097
local instance : Fact (Nat.Prime 308437) := ⟨Elkies28.K28Q023.datum043.prime⟩
noncomputable def split : SplitData 308437 where
  t0 := Elkies28.K28Q023.datum043.translatedRoot
  t1 := Elkies28.K28Q023.datum044.translatedRoot
  t2 := Elkies28.K28Q023.datum045.translatedRoot
  exponent := Elkies28.K28Q023.datum043.exponent
  root0 := Elkies28.K28Q023.datum043.root
  root1 := Elkies28.K28Q023.datum044.root
  root2 := Elkies28.K28Q023.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138097)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26660, by decide⟩ ⟨26661, by decide⟩ ⟨26662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138097) = [(26660, 2), (26661, 2), (26662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum043 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum044 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum045 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum043 (mem133 Elkies28.K28Q023.datum043 hm0) ⟨26660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum044 (mem133 Elkies28.K28Q023.datum044 hm1) ⟨26661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum045 (mem133 Elkies28.K28Q023.datum045 hm2) ⟨26662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138097

namespace Row138098
local instance : Fact (Nat.Prime 308569) := ⟨Elkies28.K28Q023.datum055.prime⟩
noncomputable def split : SplitData 308569 where
  t0 := Elkies28.K28Q023.datum055.translatedRoot
  t1 := Elkies28.K28Q023.datum056.translatedRoot
  t2 := Elkies28.K28Q023.datum057.translatedRoot
  exponent := Elkies28.K28Q023.datum055.exponent
  root0 := Elkies28.K28Q023.datum055.root
  root1 := Elkies28.K28Q023.datum056.root
  root2 := Elkies28.K28Q023.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138098)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26672, by decide⟩ ⟨26673, by decide⟩ ⟨26674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138098) = [(26672, 2), (26673, 2), (26674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum055 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum056 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum057 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum055 (mem133 Elkies28.K28Q023.datum055 hm0) ⟨26672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum056 (mem133 Elkies28.K28Q023.datum056 hm1) ⟨26673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum057 (mem133 Elkies28.K28Q023.datum057 hm2) ⟨26674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138098

namespace Row138099
local instance : Fact (Nat.Prime 308597) := ⟨Elkies28.K28Q023.datum060.prime⟩
noncomputable def split : SplitData 308597 where
  t0 := Elkies28.K28Q023.datum060.translatedRoot
  t1 := Elkies28.K28Q023.datum061.translatedRoot
  t2 := Elkies28.K28Q023.datum062.translatedRoot
  exponent := Elkies28.K28Q023.datum060.exponent
  root0 := Elkies28.K28Q023.datum060.root
  root1 := Elkies28.K28Q023.datum061.root
  root2 := Elkies28.K28Q023.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138099)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26677, by decide⟩ ⟨26678, by decide⟩ ⟨26679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138099) = [(26677, 2), (26678, 2), (26679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum060 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum061 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum062 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum060 (mem133 Elkies28.K28Q023.datum060 hm0) ⟨26677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum061 (mem133 Elkies28.K28Q023.datum061 hm1) ⟨26678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum062 (mem133 Elkies28.K28Q023.datum062 hm2) ⟨26679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138099

namespace Row138100
local instance : Fact (Nat.Prime 308621) := ⟨Elkies28.K28Q023.datum063.prime⟩
noncomputable def split : SplitData 308621 where
  t0 := Elkies28.K28Q023.datum063.translatedRoot
  t1 := Elkies28.K28Q023.datum064.translatedRoot
  t2 := Elkies28.K28Q023.datum065.translatedRoot
  exponent := Elkies28.K28Q023.datum063.exponent
  root0 := Elkies28.K28Q023.datum063.root
  root1 := Elkies28.K28Q023.datum064.root
  root2 := Elkies28.K28Q023.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138100)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26680, by decide⟩ ⟨26681, by decide⟩ ⟨26682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138100) = [(26680, 2), (26681, 2), (26682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum063 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum064 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum065 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum063 (mem133 Elkies28.K28Q023.datum063 hm0) ⟨26680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum064 (mem133 Elkies28.K28Q023.datum064 hm1) ⟨26681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum065 (mem133 Elkies28.K28Q023.datum065 hm2) ⟨26682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138100

namespace Row138101
local instance : Fact (Nat.Prime 308681) := ⟨Elkies28.K28Q023.datum067.prime⟩
noncomputable def split : SplitData 308681 where
  t0 := Elkies28.K28Q023.datum067.translatedRoot
  t1 := Elkies28.K28Q023.datum068.translatedRoot
  t2 := Elkies28.K28Q023.datum069.translatedRoot
  exponent := Elkies28.K28Q023.datum067.exponent
  root0 := Elkies28.K28Q023.datum067.root
  root1 := Elkies28.K28Q023.datum068.root
  root2 := Elkies28.K28Q023.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138101)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26684, by decide⟩ ⟨26685, by decide⟩ ⟨26686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138101) = [(26684, 2), (26685, 2), (26686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum067 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum068 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum069 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum067 (mem133 Elkies28.K28Q023.datum067 hm0) ⟨26684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum068 (mem133 Elkies28.K28Q023.datum068 hm1) ⟨26685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum069 (mem133 Elkies28.K28Q023.datum069 hm2) ⟨26686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138101

namespace Row138102
local instance : Fact (Nat.Prime 308773) := ⟨Elkies28.K28Q023.datum073.prime⟩
noncomputable def split : SplitData 308773 where
  t0 := Elkies28.K28Q023.datum073.translatedRoot
  t1 := Elkies28.K28Q023.datum074.translatedRoot
  t2 := Elkies28.K28Q023.datum075.translatedRoot
  exponent := Elkies28.K28Q023.datum073.exponent
  root0 := Elkies28.K28Q023.datum073.root
  root1 := Elkies28.K28Q023.datum074.root
  root2 := Elkies28.K28Q023.datum075.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138102)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26690, by decide⟩ ⟨26691, by decide⟩ ⟨26692, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138102) = [(26690, 2), (26691, 2), (26692, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum073 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum074 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum075 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum073 (mem133 Elkies28.K28Q023.datum073 hm0) ⟨26690, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum074 (mem133 Elkies28.K28Q023.datum074 hm1) ⟨26691, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum075 (mem133 Elkies28.K28Q023.datum075 hm2) ⟨26692, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138102

namespace Row138103
local instance : Fact (Nat.Prime 308801) := ⟨Elkies28.K28Q023.datum076.prime⟩
noncomputable def split : SplitData 308801 where
  t0 := Elkies28.K28Q023.datum076.translatedRoot
  t1 := Elkies28.K28Q023.datum077.translatedRoot
  t2 := Elkies28.K28Q023.datum078.translatedRoot
  exponent := Elkies28.K28Q023.datum076.exponent
  root0 := Elkies28.K28Q023.datum076.root
  root1 := Elkies28.K28Q023.datum077.root
  root2 := Elkies28.K28Q023.datum078.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138103)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26693, by decide⟩ ⟨26694, by decide⟩ ⟨26695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138103) = [(26693, 2), (26694, 2), (26695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum076 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum077 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum078 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum076 (mem133 Elkies28.K28Q023.datum076 hm0) ⟨26693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum077 (mem133 Elkies28.K28Q023.datum077 hm1) ⟨26694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum078 (mem133 Elkies28.K28Q023.datum078 hm2) ⟨26695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138103

namespace Row138104
local instance : Fact (Nat.Prime 309007) := ⟨Elkies28.K28Q023.datum089.prime⟩
noncomputable def split : SplitData 309007 where
  t0 := Elkies28.K28Q023.datum089.translatedRoot
  t1 := Elkies28.K28Q023.datum090.translatedRoot
  t2 := Elkies28.K28Q023.datum091.translatedRoot
  exponent := Elkies28.K28Q023.datum089.exponent
  root0 := Elkies28.K28Q023.datum089.root
  root1 := Elkies28.K28Q023.datum090.root
  root2 := Elkies28.K28Q023.datum091.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138104)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26706, by decide⟩ ⟨26707, by decide⟩ ⟨26708, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138104) = [(26706, 2), (26707, 2), (26708, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum089 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum090 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum091 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum089 (mem133 Elkies28.K28Q023.datum089 hm0) ⟨26706, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum090 (mem133 Elkies28.K28Q023.datum090 hm1) ⟨26707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum091 (mem133 Elkies28.K28Q023.datum091 hm2) ⟨26708, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138104

namespace Row138105
local instance : Fact (Nat.Prime 309031) := ⟨Elkies28.K28Q023.datum094.prime⟩
noncomputable def split : SplitData 309031 where
  t0 := Elkies28.K28Q023.datum094.translatedRoot
  t1 := Elkies28.K28Q023.datum095.translatedRoot
  t2 := Elkies28.K28Q023.datum096.translatedRoot
  exponent := Elkies28.K28Q023.datum094.exponent
  root0 := Elkies28.K28Q023.datum094.root
  root1 := Elkies28.K28Q023.datum095.root
  root2 := Elkies28.K28Q023.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138105)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26711, by decide⟩ ⟨26712, by decide⟩ ⟨26713, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138105) = [(26711, 2), (26712, 2), (26713, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum094 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum095 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum096 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum094 (mem133 Elkies28.K28Q023.datum094 hm0) ⟨26711, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum095 (mem133 Elkies28.K28Q023.datum095 hm1) ⟨26712, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum096 (mem133 Elkies28.K28Q023.datum096 hm2) ⟨26713, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138105

namespace Row138106
local instance : Fact (Nat.Prime 309091) := ⟨Elkies28.K28Q023.datum099.prime⟩
noncomputable def split : SplitData 309091 where
  t0 := Elkies28.K28Q023.datum099.translatedRoot
  t1 := Elkies28.K28Q023.datum100.translatedRoot
  t2 := Elkies28.K28Q023.datum101.translatedRoot
  exponent := Elkies28.K28Q023.datum099.exponent
  root0 := Elkies28.K28Q023.datum099.root
  root1 := Elkies28.K28Q023.datum100.root
  root2 := Elkies28.K28Q023.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138106)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26716, by decide⟩ ⟨26717, by decide⟩ ⟨26718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138106) = [(26716, 2), (26717, 2), (26718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum099 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum100 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum101 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum099 (mem133 Elkies28.K28Q023.datum099 hm0) ⟨26716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum100 (mem133 Elkies28.K28Q023.datum100 hm1) ⟨26717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum101 (mem133 Elkies28.K28Q023.datum101 hm2) ⟨26718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138106

namespace Row138107
local instance : Fact (Nat.Prime 309173) := ⟨Elkies28.K28Q023.datum109.prime⟩
noncomputable def split : SplitData 309173 where
  t0 := Elkies28.K28Q023.datum109.translatedRoot
  t1 := Elkies28.K28Q023.datum110.translatedRoot
  t2 := Elkies28.K28Q023.datum111.translatedRoot
  exponent := Elkies28.K28Q023.datum109.exponent
  root0 := Elkies28.K28Q023.datum109.root
  root1 := Elkies28.K28Q023.datum110.root
  root2 := Elkies28.K28Q023.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138107)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26726, by decide⟩ ⟨26727, by decide⟩ ⟨26728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138107) = [(26726, 2), (26727, 2), (26728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum109 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum110 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum111 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum109 (mem133 Elkies28.K28Q023.datum109 hm0) ⟨26726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum110 (mem133 Elkies28.K28Q023.datum110 hm1) ⟨26727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum111 (mem133 Elkies28.K28Q023.datum111 hm2) ⟨26728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138107

namespace Row138108
local instance : Fact (Nat.Prime 309223) := ⟨Elkies28.K28Q023.datum112.prime⟩
noncomputable def split : SplitData 309223 where
  t0 := Elkies28.K28Q023.datum112.translatedRoot
  t1 := Elkies28.K28Q023.datum113.translatedRoot
  t2 := Elkies28.K28Q023.datum114.translatedRoot
  exponent := Elkies28.K28Q023.datum112.exponent
  root0 := Elkies28.K28Q023.datum112.root
  root1 := Elkies28.K28Q023.datum113.root
  root2 := Elkies28.K28Q023.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138108)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26729, by decide⟩ ⟨26730, by decide⟩ ⟨26731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138108) = [(26729, 2), (26730, 2), (26731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum112 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum113 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum114 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum112 (mem133 Elkies28.K28Q023.datum112 hm0) ⟨26729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum113 (mem133 Elkies28.K28Q023.datum113 hm1) ⟨26730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum114 (mem133 Elkies28.K28Q023.datum114 hm2) ⟨26731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138108

namespace Row138109
local instance : Fact (Nat.Prime 309251) := ⟨Elkies28.K28Q023.datum116.prime⟩
noncomputable def split : SplitData 309251 where
  t0 := Elkies28.K28Q023.datum116.translatedRoot
  t1 := Elkies28.K28Q023.datum117.translatedRoot
  t2 := Elkies28.K28Q023.datum118.translatedRoot
  exponent := Elkies28.K28Q023.datum116.exponent
  root0 := Elkies28.K28Q023.datum116.root
  root1 := Elkies28.K28Q023.datum117.root
  root2 := Elkies28.K28Q023.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138109)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26733, by decide⟩ ⟨26734, by decide⟩ ⟨26735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138109) = [(26733, 2), (26734, 2), (26735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum116 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum117 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum118 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum116 (mem133 Elkies28.K28Q023.datum116 hm0) ⟨26733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum117 (mem133 Elkies28.K28Q023.datum117 hm1) ⟨26734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum118 (mem133 Elkies28.K28Q023.datum118 hm2) ⟨26735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138109

namespace Row138110
local instance : Fact (Nat.Prime 309269) := ⟨Elkies28.K28Q023.datum119.prime⟩
noncomputable def split : SplitData 309269 where
  t0 := Elkies28.K28Q023.datum119.translatedRoot
  t1 := Elkies28.K28Q023.datum120.translatedRoot
  t2 := Elkies28.K28Q023.datum121.translatedRoot
  exponent := Elkies28.K28Q023.datum119.exponent
  root0 := Elkies28.K28Q023.datum119.root
  root1 := Elkies28.K28Q023.datum120.root
  root2 := Elkies28.K28Q023.datum121.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138110)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26736, by decide⟩ ⟨26737, by decide⟩ ⟨26738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138110) = [(26736, 2), (26737, 2), (26738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum119 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum120 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum121 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum119 (mem133 Elkies28.K28Q023.datum119 hm0) ⟨26736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum120 (mem133 Elkies28.K28Q023.datum120 hm1) ⟨26737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum121 (mem133 Elkies28.K28Q023.datum121 hm2) ⟨26738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138110

namespace Row138111
local instance : Fact (Nat.Prime 309293) := ⟨Elkies28.K28Q023.datum123.prime⟩
noncomputable def split : SplitData 309293 where
  t0 := Elkies28.K28Q023.datum123.translatedRoot
  t1 := Elkies28.K28Q023.datum124.translatedRoot
  t2 := Elkies28.K28Q023.datum125.translatedRoot
  exponent := Elkies28.K28Q023.datum123.exponent
  root0 := Elkies28.K28Q023.datum123.root
  root1 := Elkies28.K28Q023.datum124.root
  root2 := Elkies28.K28Q023.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138111)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26740, by decide⟩ ⟨26741, by decide⟩ ⟨26742, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138111) = [(26740, 2), (26741, 2), (26742, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum123 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum124 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum125 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum123 (mem133 Elkies28.K28Q023.datum123 hm0) ⟨26740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum124 (mem133 Elkies28.K28Q023.datum124 hm1) ⟨26741, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum125 (mem133 Elkies28.K28Q023.datum125 hm2) ⟨26742, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138111

namespace Row138112
local instance : Fact (Nat.Prime 309317) := ⟨Elkies28.K28Q023.datum127.prime⟩
noncomputable def split : SplitData 309317 where
  t0 := Elkies28.K28Q023.datum127.translatedRoot
  t1 := Elkies28.K28Q023.datum128.translatedRoot
  t2 := Elkies28.K28Q023.datum129.translatedRoot
  exponent := Elkies28.K28Q023.datum127.exponent
  root0 := Elkies28.K28Q023.datum127.root
  root1 := Elkies28.K28Q023.datum128.root
  root2 := Elkies28.K28Q023.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138112)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26744, by decide⟩ ⟨26745, by decide⟩ ⟨26746, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138112) = [(26744, 2), (26745, 2), (26746, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum127 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum128 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum129 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum127 (mem133 Elkies28.K28Q023.datum127 hm0) ⟨26744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum128 (mem133 Elkies28.K28Q023.datum128 hm1) ⟨26745, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum129 (mem133 Elkies28.K28Q023.datum129 hm2) ⟨26746, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138112

namespace Row138113
local instance : Fact (Nat.Prime 309359) := ⟨Elkies28.K28Q023.datum130.prime⟩
noncomputable def split : SplitData 309359 where
  t0 := Elkies28.K28Q023.datum130.translatedRoot
  t1 := Elkies28.K28Q023.datum131.translatedRoot
  t2 := Elkies28.K28Q023.datum132.translatedRoot
  exponent := Elkies28.K28Q023.datum130.exponent
  root0 := Elkies28.K28Q023.datum130.root
  root1 := Elkies28.K28Q023.datum131.root
  root2 := Elkies28.K28Q023.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138113)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26747, by decide⟩ ⟨26748, by decide⟩ ⟨26749, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138113) = [(26747, 2), (26748, 2), (26749, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum130 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum131 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum132 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum130 (mem133 Elkies28.K28Q023.datum130 hm0) ⟨26747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum131 (mem133 Elkies28.K28Q023.datum131 hm1) ⟨26748, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum132 (mem133 Elkies28.K28Q023.datum132 hm2) ⟨26749, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138113

namespace Row138114
local instance : Fact (Nat.Prime 309391) := ⟨Elkies28.K28Q023.datum133.prime⟩
noncomputable def split : SplitData 309391 where
  t0 := Elkies28.K28Q023.datum133.translatedRoot
  t1 := Elkies28.K28Q023.datum134.translatedRoot
  t2 := Elkies28.K28Q023.datum135.translatedRoot
  exponent := Elkies28.K28Q023.datum133.exponent
  root0 := Elkies28.K28Q023.datum133.root
  root1 := Elkies28.K28Q023.datum134.root
  root2 := Elkies28.K28Q023.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138114)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26750, by decide⟩ ⟨26751, by decide⟩ ⟨26752, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138114) = [(26750, 2), (26751, 2), (26752, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum133 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum134 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum135 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum133 (mem133 Elkies28.K28Q023.datum133 hm0) ⟨26750, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum134 (mem133 Elkies28.K28Q023.datum134 hm1) ⟨26751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum135 (mem133 Elkies28.K28Q023.datum135 hm2) ⟨26752, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138114

namespace Row138115
local instance : Fact (Nat.Prime 309457) := ⟨Elkies28.K28Q023.datum137.prime⟩
noncomputable def split : SplitData 309457 where
  t0 := Elkies28.K28Q023.datum137.translatedRoot
  t1 := Elkies28.K28Q023.datum138.translatedRoot
  t2 := Elkies28.K28Q023.datum139.translatedRoot
  exponent := Elkies28.K28Q023.datum137.exponent
  root0 := Elkies28.K28Q023.datum137.root
  root1 := Elkies28.K28Q023.datum138.root
  root2 := Elkies28.K28Q023.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138115)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26754, by decide⟩ ⟨26755, by decide⟩ ⟨26756, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138115) = [(26754, 2), (26755, 2), (26756, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum137 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum138 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum139 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum137 (mem133 Elkies28.K28Q023.datum137 hm0) ⟨26754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum138 (mem133 Elkies28.K28Q023.datum138 hm1) ⟨26755, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum139 (mem133 Elkies28.K28Q023.datum139 hm2) ⟨26756, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138115

namespace Row138116
local instance : Fact (Nat.Prime 309599) := ⟨Elkies28.K28Q023.datum145.prime⟩
noncomputable def split : SplitData 309599 where
  t0 := Elkies28.K28Q023.datum145.translatedRoot
  t1 := Elkies28.K28Q023.datum146.translatedRoot
  t2 := Elkies28.K28Q023.datum147.translatedRoot
  exponent := Elkies28.K28Q023.datum145.exponent
  root0 := Elkies28.K28Q023.datum145.root
  root1 := Elkies28.K28Q023.datum146.root
  root2 := Elkies28.K28Q023.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138116)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26762, by decide⟩ ⟨26763, by decide⟩ ⟨26764, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138116) = [(26762, 2), (26763, 2), (26764, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum145 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum146 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum147 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum145 (mem133 Elkies28.K28Q023.datum145 hm0) ⟨26762, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum146 (mem133 Elkies28.K28Q023.datum146 hm1) ⟨26763, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum147 (mem133 Elkies28.K28Q023.datum147 hm2) ⟨26764, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138116

namespace Row138117
local instance : Fact (Nat.Prime 309779) := ⟨Elkies28.K28Q023.datum155.prime⟩
noncomputable def split : SplitData 309779 where
  t0 := Elkies28.K28Q023.datum155.translatedRoot
  t1 := Elkies28.K28Q023.datum156.translatedRoot
  t2 := Elkies28.K28Q023.datum157.translatedRoot
  exponent := Elkies28.K28Q023.datum155.exponent
  root0 := Elkies28.K28Q023.datum155.root
  root1 := Elkies28.K28Q023.datum156.root
  root2 := Elkies28.K28Q023.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138117)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26772, by decide⟩ ⟨26773, by decide⟩ ⟨26774, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138117) = [(26772, 2), (26773, 2), (26774, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum155 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum156 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum157 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum155 (mem133 Elkies28.K28Q023.datum155 hm0) ⟨26772, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum156 (mem133 Elkies28.K28Q023.datum156 hm1) ⟨26773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum157 (mem133 Elkies28.K28Q023.datum157 hm2) ⟨26774, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138117

namespace Row138118
local instance : Fact (Nat.Prime 309853) := ⟨Elkies28.K28Q023.datum162.prime⟩
noncomputable def split : SplitData 309853 where
  t0 := Elkies28.K28Q023.datum162.translatedRoot
  t1 := Elkies28.K28Q023.datum163.translatedRoot
  t2 := Elkies28.K28Q023.datum164.translatedRoot
  exponent := Elkies28.K28Q023.datum162.exponent
  root0 := Elkies28.K28Q023.datum162.root
  root1 := Elkies28.K28Q023.datum163.root
  root2 := Elkies28.K28Q023.datum164.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138118)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26779, by decide⟩ ⟨26780, by decide⟩ ⟨26781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138118) = [(26779, 2), (26780, 2), (26781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum162 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum163 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum164 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum162 (mem133 Elkies28.K28Q023.datum162 hm0) ⟨26779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum163 (mem133 Elkies28.K28Q023.datum163 hm1) ⟨26780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum164 (mem133 Elkies28.K28Q023.datum164 hm2) ⟨26781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138118

namespace Row138119
local instance : Fact (Nat.Prime 310027) := ⟨Elkies28.K28Q023.datum172.prime⟩
noncomputable def split : SplitData 310027 where
  t0 := Elkies28.K28Q023.datum172.translatedRoot
  t1 := Elkies28.K28Q023.datum173.translatedRoot
  t2 := Elkies28.K28Q023.datum174.translatedRoot
  exponent := Elkies28.K28Q023.datum172.exponent
  root0 := Elkies28.K28Q023.datum172.root
  root1 := Elkies28.K28Q023.datum173.root
  root2 := Elkies28.K28Q023.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138119)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26789, by decide⟩ ⟨26790, by decide⟩ ⟨26791, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138119) = [(26789, 2), (26790, 2), (26791, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum172 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum173 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum174 ∈ Elkies28.K28C133.rawData := by simp [Elkies28.K28C133.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum172 (mem133 Elkies28.K28Q023.datum172 hm0) ⟨26789, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum173 (mem133 Elkies28.K28Q023.datum173 hm1) ⟨26790, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum174 (mem133 Elkies28.K28Q023.datum174 hm2) ⟨26791, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138119

namespace Row138120
local instance : Fact (Nat.Prime 310357) := ⟨Elkies28.K28Q023.datum193.prime⟩
noncomputable def split : SplitData 310357 where
  t0 := Elkies28.K28Q023.datum193.translatedRoot
  t1 := Elkies28.K28Q023.datum194.translatedRoot
  t2 := Elkies28.K28Q023.datum195.translatedRoot
  exponent := Elkies28.K28Q023.datum193.exponent
  root0 := Elkies28.K28Q023.datum193.root
  root1 := Elkies28.K28Q023.datum194.root
  root2 := Elkies28.K28Q023.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138120)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26810, by decide⟩ ⟨26811, by decide⟩ ⟨26812, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138120) = [(26810, 2), (26811, 2), (26812, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum193 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum194 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum195 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum193 (mem134 Elkies28.K28Q023.datum193 hm0) ⟨26810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum194 (mem134 Elkies28.K28Q023.datum194 hm1) ⟨26811, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum195 (mem134 Elkies28.K28Q023.datum195 hm2) ⟨26812, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138120

namespace Row138121
local instance : Fact (Nat.Prime 310439) := ⟨Elkies28.K28Q023.datum200.prime⟩
noncomputable def split : SplitData 310439 where
  t0 := Elkies28.K28Q023.datum200.translatedRoot
  t1 := Elkies28.K28Q023.datum201.translatedRoot
  t2 := Elkies28.K28Q023.datum202.translatedRoot
  exponent := Elkies28.K28Q023.datum200.exponent
  root0 := Elkies28.K28Q023.datum200.root
  root1 := Elkies28.K28Q023.datum201.root
  root2 := Elkies28.K28Q023.datum202.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138121)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26817, by decide⟩ ⟨26818, by decide⟩ ⟨26819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138121) = [(26817, 2), (26818, 2), (26819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum200 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum201 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum202 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum200 (mem134 Elkies28.K28Q023.datum200 hm0) ⟨26817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum201 (mem134 Elkies28.K28Q023.datum201 hm1) ⟨26818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum202 (mem134 Elkies28.K28Q023.datum202 hm2) ⟨26819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138121

namespace Row138122
local instance : Fact (Nat.Prime 310547) := ⟨Elkies28.K28Q023.datum206.prime⟩
noncomputable def split : SplitData 310547 where
  t0 := Elkies28.K28Q023.datum206.translatedRoot
  t1 := Elkies28.K28Q023.datum207.translatedRoot
  t2 := Elkies28.K28Q023.datum208.translatedRoot
  exponent := Elkies28.K28Q023.datum206.exponent
  root0 := Elkies28.K28Q023.datum206.root
  root1 := Elkies28.K28Q023.datum207.root
  root2 := Elkies28.K28Q023.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138122)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26823, by decide⟩ ⟨26824, by decide⟩ ⟨26825, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138122) = [(26823, 2), (26824, 2), (26825, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum206 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum207 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum208 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum206 (mem134 Elkies28.K28Q023.datum206 hm0) ⟨26823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum207 (mem134 Elkies28.K28Q023.datum207 hm1) ⟨26824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum208 (mem134 Elkies28.K28Q023.datum208 hm2) ⟨26825, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138122

namespace Row138123
local instance : Fact (Nat.Prime 310643) := ⟨Elkies28.K28Q023.datum213.prime⟩
noncomputable def split : SplitData 310643 where
  t0 := Elkies28.K28Q023.datum213.translatedRoot
  t1 := Elkies28.K28Q023.datum214.translatedRoot
  t2 := Elkies28.K28Q023.datum215.translatedRoot
  exponent := Elkies28.K28Q023.datum213.exponent
  root0 := Elkies28.K28Q023.datum213.root
  root1 := Elkies28.K28Q023.datum214.root
  root2 := Elkies28.K28Q023.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138123)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26830, by decide⟩ ⟨26831, by decide⟩ ⟨26832, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138123) = [(26830, 2), (26831, 2), (26832, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum213 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum214 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum215 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum213 (mem134 Elkies28.K28Q023.datum213 hm0) ⟨26830, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum214 (mem134 Elkies28.K28Q023.datum214 hm1) ⟨26831, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum215 (mem134 Elkies28.K28Q023.datum215 hm2) ⟨26832, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138123

namespace Row138124
local instance : Fact (Nat.Prime 310721) := ⟨Elkies28.K28Q023.datum219.prime⟩
noncomputable def split : SplitData 310721 where
  t0 := Elkies28.K28Q023.datum219.translatedRoot
  t1 := Elkies28.K28Q023.datum220.translatedRoot
  t2 := Elkies28.K28Q023.datum221.translatedRoot
  exponent := Elkies28.K28Q023.datum219.exponent
  root0 := Elkies28.K28Q023.datum219.root
  root1 := Elkies28.K28Q023.datum220.root
  root2 := Elkies28.K28Q023.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138124)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26836, by decide⟩ ⟨26837, by decide⟩ ⟨26838, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138124) = [(26836, 2), (26837, 2), (26838, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum219 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum220 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum221 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum219 (mem134 Elkies28.K28Q023.datum219 hm0) ⟨26836, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum220 (mem134 Elkies28.K28Q023.datum220 hm1) ⟨26837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum221 (mem134 Elkies28.K28Q023.datum221 hm2) ⟨26838, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138124

namespace Row138125
local instance : Fact (Nat.Prime 310727) := ⟨Elkies28.K28Q023.datum222.prime⟩
noncomputable def split : SplitData 310727 where
  t0 := Elkies28.K28Q023.datum222.translatedRoot
  t1 := Elkies28.K28Q023.datum223.translatedRoot
  t2 := Elkies28.K28Q023.datum224.translatedRoot
  exponent := Elkies28.K28Q023.datum222.exponent
  root0 := Elkies28.K28Q023.datum222.root
  root1 := Elkies28.K28Q023.datum223.root
  root2 := Elkies28.K28Q023.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138125)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26839, by decide⟩ ⟨26840, by decide⟩ ⟨26841, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138125) = [(26839, 2), (26840, 2), (26841, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum222 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum223 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum224 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum222 (mem134 Elkies28.K28Q023.datum222 hm0) ⟨26839, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum223 (mem134 Elkies28.K28Q023.datum223 hm1) ⟨26840, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum224 (mem134 Elkies28.K28Q023.datum224 hm2) ⟨26841, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138125

namespace Row138126
local instance : Fact (Nat.Prime 310771) := ⟨Elkies28.K28Q023.datum228.prime⟩
noncomputable def split : SplitData 310771 where
  t0 := Elkies28.K28Q023.datum228.translatedRoot
  t1 := Elkies28.K28Q023.datum229.translatedRoot
  t2 := Elkies28.K28Q023.datum230.translatedRoot
  exponent := Elkies28.K28Q023.datum228.exponent
  root0 := Elkies28.K28Q023.datum228.root
  root1 := Elkies28.K28Q023.datum229.root
  root2 := Elkies28.K28Q023.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138126)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26845, by decide⟩ ⟨26846, by decide⟩ ⟨26847, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138126) = [(26845, 2), (26846, 2), (26847, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum228 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum229 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum230 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum228 (mem134 Elkies28.K28Q023.datum228 hm0) ⟨26845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum229 (mem134 Elkies28.K28Q023.datum229 hm1) ⟨26846, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum230 (mem134 Elkies28.K28Q023.datum230 hm2) ⟨26847, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138126

namespace Row138127
local instance : Fact (Nat.Prime 310829) := ⟨Elkies28.K28Q023.datum234.prime⟩
noncomputable def split : SplitData 310829 where
  t0 := Elkies28.K28Q023.datum234.translatedRoot
  t1 := Elkies28.K28Q023.datum235.translatedRoot
  t2 := Elkies28.K28Q023.datum236.translatedRoot
  exponent := Elkies28.K28Q023.datum234.exponent
  root0 := Elkies28.K28Q023.datum234.root
  root1 := Elkies28.K28Q023.datum235.root
  root2 := Elkies28.K28Q023.datum236.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138127)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26851, by decide⟩ ⟨26852, by decide⟩ ⟨26853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138127) = [(26851, 2), (26852, 2), (26853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum234 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum235 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum236 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum234 (mem134 Elkies28.K28Q023.datum234 hm0) ⟨26851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum235 (mem134 Elkies28.K28Q023.datum235 hm1) ⟨26852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum236 (mem134 Elkies28.K28Q023.datum236 hm2) ⟨26853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138127

namespace Row138128
local instance : Fact (Nat.Prime 310867) := ⟨Elkies28.K28Q023.datum239.prime⟩
noncomputable def split : SplitData 310867 where
  t0 := Elkies28.K28Q023.datum239.translatedRoot
  t1 := Elkies28.K28Q023.datum240.translatedRoot
  t2 := Elkies28.K28Q023.datum241.translatedRoot
  exponent := Elkies28.K28Q023.datum239.exponent
  root0 := Elkies28.K28Q023.datum239.root
  root1 := Elkies28.K28Q023.datum240.root
  root2 := Elkies28.K28Q023.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138128)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26856, by decide⟩ ⟨26857, by decide⟩ ⟨26858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138128) = [(26856, 2), (26857, 2), (26858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum239 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum240 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum241 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum239 (mem134 Elkies28.K28Q023.datum239 hm0) ⟨26856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum240 (mem134 Elkies28.K28Q023.datum240 hm1) ⟨26857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum241 (mem134 Elkies28.K28Q023.datum241 hm2) ⟨26858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138128

namespace Row138129
local instance : Fact (Nat.Prime 310883) := ⟨Elkies28.K28Q023.datum242.prime⟩
noncomputable def split : SplitData 310883 where
  t0 := Elkies28.K28Q023.datum242.translatedRoot
  t1 := Elkies28.K28Q023.datum243.translatedRoot
  t2 := Elkies28.K28Q023.datum244.translatedRoot
  exponent := Elkies28.K28Q023.datum242.exponent
  root0 := Elkies28.K28Q023.datum242.root
  root1 := Elkies28.K28Q023.datum243.root
  root2 := Elkies28.K28Q023.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138129)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26859, by decide⟩ ⟨26860, by decide⟩ ⟨26861, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138129) = [(26859, 2), (26860, 2), (26861, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum242 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum243 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum244 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum242 (mem134 Elkies28.K28Q023.datum242 hm0) ⟨26859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum243 (mem134 Elkies28.K28Q023.datum243 hm1) ⟨26860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum244 (mem134 Elkies28.K28Q023.datum244 hm2) ⟨26861, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138129

namespace Row138130
local instance : Fact (Nat.Prime 311027) := ⟨Elkies28.K28Q023.datum249.prime⟩
noncomputable def split : SplitData 311027 where
  t0 := Elkies28.K28Q023.datum249.translatedRoot
  t1 := Elkies28.K28Q023.datum250.translatedRoot
  t2 := Elkies28.K28Q023.datum251.translatedRoot
  exponent := Elkies28.K28Q023.datum249.exponent
  root0 := Elkies28.K28Q023.datum249.root
  root1 := Elkies28.K28Q023.datum250.root
  root2 := Elkies28.K28Q023.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138130)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26866, by decide⟩ ⟨26867, by decide⟩ ⟨26868, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138130) = [(26866, 2), (26867, 2), (26868, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum249 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum250 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum251 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum249 (mem134 Elkies28.K28Q023.datum249 hm0) ⟨26866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum250 (mem134 Elkies28.K28Q023.datum250 hm1) ⟨26867, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum251 (mem134 Elkies28.K28Q023.datum251 hm2) ⟨26868, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138130

namespace Row138131
local instance : Fact (Nat.Prime 311123) := ⟨Elkies28.K28Q023.datum254.prime⟩
noncomputable def split : SplitData 311123 where
  t0 := Elkies28.K28Q023.datum254.translatedRoot
  t1 := Elkies28.K28Q023.datum255.translatedRoot
  t2 := Elkies28.K28Q023.datum256.translatedRoot
  exponent := Elkies28.K28Q023.datum254.exponent
  root0 := Elkies28.K28Q023.datum254.root
  root1 := Elkies28.K28Q023.datum255.root
  root2 := Elkies28.K28Q023.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138131)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26871, by decide⟩ ⟨26872, by decide⟩ ⟨26873, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138131) = [(26871, 2), (26872, 2), (26873, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum254 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum255 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum256 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum254 (mem134 Elkies28.K28Q023.datum254 hm0) ⟨26871, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum255 (mem134 Elkies28.K28Q023.datum255 hm1) ⟨26872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum256 (mem134 Elkies28.K28Q023.datum256 hm2) ⟨26873, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138131

namespace Row138132
local instance : Fact (Nat.Prime 311137) := ⟨Elkies28.K28Q023.datum257.prime⟩
noncomputable def split : SplitData 311137 where
  t0 := Elkies28.K28Q023.datum257.translatedRoot
  t1 := Elkies28.K28Q023.datum258.translatedRoot
  t2 := Elkies28.K28Q023.datum259.translatedRoot
  exponent := Elkies28.K28Q023.datum257.exponent
  root0 := Elkies28.K28Q023.datum257.root
  root1 := Elkies28.K28Q023.datum258.root
  root2 := Elkies28.K28Q023.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138132)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26874, by decide⟩ ⟨26875, by decide⟩ ⟨26876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138132) = [(26874, 2), (26875, 2), (26876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum257 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum258 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum259 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum257 (mem134 Elkies28.K28Q023.datum257 hm0) ⟨26874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum258 (mem134 Elkies28.K28Q023.datum258 hm1) ⟨26875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum259 (mem134 Elkies28.K28Q023.datum259 hm2) ⟨26876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138132

namespace Row138133
local instance : Fact (Nat.Prime 311197) := ⟨Elkies28.K28Q023.datum264.prime⟩
noncomputable def split : SplitData 311197 where
  t0 := Elkies28.K28Q023.datum264.translatedRoot
  t1 := Elkies28.K28Q023.datum265.translatedRoot
  t2 := Elkies28.K28Q023.datum266.translatedRoot
  exponent := Elkies28.K28Q023.datum264.exponent
  root0 := Elkies28.K28Q023.datum264.root
  root1 := Elkies28.K28Q023.datum265.root
  root2 := Elkies28.K28Q023.datum266.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138133)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26881, by decide⟩ ⟨26882, by decide⟩ ⟨26883, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138133) = [(26881, 2), (26882, 2), (26883, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum264 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum265 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum266 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum264 (mem134 Elkies28.K28Q023.datum264 hm0) ⟨26881, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum265 (mem134 Elkies28.K28Q023.datum265 hm1) ⟨26882, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum266 (mem134 Elkies28.K28Q023.datum266 hm2) ⟨26883, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138133

namespace Row138134
local instance : Fact (Nat.Prime 311203) := ⟨Elkies28.K28Q023.datum267.prime⟩
noncomputable def split : SplitData 311203 where
  t0 := Elkies28.K28Q023.datum267.translatedRoot
  t1 := Elkies28.K28Q023.datum268.translatedRoot
  t2 := Elkies28.K28Q023.datum269.translatedRoot
  exponent := Elkies28.K28Q023.datum267.exponent
  root0 := Elkies28.K28Q023.datum267.root
  root1 := Elkies28.K28Q023.datum268.root
  root2 := Elkies28.K28Q023.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138134)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26884, by decide⟩ ⟨26885, by decide⟩ ⟨26886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138134) = [(26884, 2), (26885, 2), (26886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum267 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum268 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum269 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum267 (mem134 Elkies28.K28Q023.datum267 hm0) ⟨26884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum268 (mem134 Elkies28.K28Q023.datum268 hm1) ⟨26885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum269 (mem134 Elkies28.K28Q023.datum269 hm2) ⟨26886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138134

namespace Row138135
local instance : Fact (Nat.Prime 311237) := ⟨Elkies28.K28Q023.datum270.prime⟩
noncomputable def split : SplitData 311237 where
  t0 := Elkies28.K28Q023.datum270.translatedRoot
  t1 := Elkies28.K28Q023.datum271.translatedRoot
  t2 := Elkies28.K28Q023.datum272.translatedRoot
  exponent := Elkies28.K28Q023.datum270.exponent
  root0 := Elkies28.K28Q023.datum270.root
  root1 := Elkies28.K28Q023.datum271.root
  root2 := Elkies28.K28Q023.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138135)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26887, by decide⟩ ⟨26888, by decide⟩ ⟨26889, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138135) = [(26887, 2), (26888, 2), (26889, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum270 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum271 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum272 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum270 (mem134 Elkies28.K28Q023.datum270 hm0) ⟨26887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum271 (mem134 Elkies28.K28Q023.datum271 hm1) ⟨26888, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum272 (mem134 Elkies28.K28Q023.datum272 hm2) ⟨26889, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138135

namespace Row138136
local instance : Fact (Nat.Prime 311329) := ⟨Elkies28.K28Q023.datum277.prime⟩
noncomputable def split : SplitData 311329 where
  t0 := Elkies28.K28Q023.datum277.translatedRoot
  t1 := Elkies28.K28Q023.datum278.translatedRoot
  t2 := Elkies28.K28Q023.datum279.translatedRoot
  exponent := Elkies28.K28Q023.datum277.exponent
  root0 := Elkies28.K28Q023.datum277.root
  root1 := Elkies28.K28Q023.datum278.root
  root2 := Elkies28.K28Q023.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138136)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26894, by decide⟩ ⟨26895, by decide⟩ ⟨26896, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138136) = [(26894, 2), (26895, 2), (26896, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum277 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum278 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum279 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum277 (mem134 Elkies28.K28Q023.datum277 hm0) ⟨26894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum278 (mem134 Elkies28.K28Q023.datum278 hm1) ⟨26895, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum279 (mem134 Elkies28.K28Q023.datum279 hm2) ⟨26896, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138136

namespace Row138137
local instance : Fact (Nat.Prime 311371) := ⟨Elkies28.K28Q023.datum281.prime⟩
noncomputable def split : SplitData 311371 where
  t0 := Elkies28.K28Q023.datum281.translatedRoot
  t1 := Elkies28.K28Q023.datum282.translatedRoot
  t2 := Elkies28.K28Q023.datum283.translatedRoot
  exponent := Elkies28.K28Q023.datum281.exponent
  root0 := Elkies28.K28Q023.datum281.root
  root1 := Elkies28.K28Q023.datum282.root
  root2 := Elkies28.K28Q023.datum283.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138137)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26898, by decide⟩ ⟨26899, by decide⟩ ⟨26900, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138137) = [(26898, 2), (26899, 2), (26900, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum281 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum282 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum283 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum281 (mem134 Elkies28.K28Q023.datum281 hm0) ⟨26898, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum282 (mem134 Elkies28.K28Q023.datum282 hm1) ⟨26899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum283 (mem134 Elkies28.K28Q023.datum283 hm2) ⟨26900, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138137

namespace Row138138
local instance : Fact (Nat.Prime 311537) := ⟨Elkies28.K28Q023.datum288.prime⟩
noncomputable def split : SplitData 311537 where
  t0 := Elkies28.K28Q023.datum288.translatedRoot
  t1 := Elkies28.K28Q023.datum289.translatedRoot
  t2 := Elkies28.K28Q023.datum290.translatedRoot
  exponent := Elkies28.K28Q023.datum288.exponent
  root0 := Elkies28.K28Q023.datum288.root
  root1 := Elkies28.K28Q023.datum289.root
  root2 := Elkies28.K28Q023.datum290.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138138)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26905, by decide⟩ ⟨26906, by decide⟩ ⟨26907, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138138) = [(26905, 2), (26906, 2), (26907, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum288 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum289 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum290 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum288 (mem134 Elkies28.K28Q023.datum288 hm0) ⟨26905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum289 (mem134 Elkies28.K28Q023.datum289 hm1) ⟨26906, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum290 (mem134 Elkies28.K28Q023.datum290 hm2) ⟨26907, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138138

namespace Row138139
local instance : Fact (Nat.Prime 311539) := ⟨Elkies28.K28Q023.datum291.prime⟩
noncomputable def split : SplitData 311539 where
  t0 := Elkies28.K28Q023.datum291.translatedRoot
  t1 := Elkies28.K28Q023.datum292.translatedRoot
  t2 := Elkies28.K28Q023.datum293.translatedRoot
  exponent := Elkies28.K28Q023.datum291.exponent
  root0 := Elkies28.K28Q023.datum291.root
  root1 := Elkies28.K28Q023.datum292.root
  root2 := Elkies28.K28Q023.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138139)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26908, by decide⟩ ⟨26909, by decide⟩ ⟨26910, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138139) = [(26908, 2), (26909, 2), (26910, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum291 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum292 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum293 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum291 (mem134 Elkies28.K28Q023.datum291 hm0) ⟨26908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum292 (mem134 Elkies28.K28Q023.datum292 hm1) ⟨26909, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum293 (mem134 Elkies28.K28Q023.datum293 hm2) ⟨26910, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138139

namespace Row138140
local instance : Fact (Nat.Prime 311557) := ⟨Elkies28.K28Q023.datum295.prime⟩
noncomputable def split : SplitData 311557 where
  t0 := Elkies28.K28Q023.datum295.translatedRoot
  t1 := Elkies28.K28Q023.datum296.translatedRoot
  t2 := Elkies28.K28Q023.datum297.translatedRoot
  exponent := Elkies28.K28Q023.datum295.exponent
  root0 := Elkies28.K28Q023.datum295.root
  root1 := Elkies28.K28Q023.datum296.root
  root2 := Elkies28.K28Q023.datum297.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138140)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26912, by decide⟩ ⟨26913, by decide⟩ ⟨26914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138140) = [(26912, 2), (26913, 2), (26914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum295 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum296 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum297 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum295 (mem134 Elkies28.K28Q023.datum295 hm0) ⟨26912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum296 (mem134 Elkies28.K28Q023.datum296 hm1) ⟨26913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum297 (mem134 Elkies28.K28Q023.datum297 hm2) ⟨26914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138140

namespace Row138141
local instance : Fact (Nat.Prime 311659) := ⟨Elkies28.K28Q023.datum301.prime⟩
noncomputable def split : SplitData 311659 where
  t0 := Elkies28.K28Q023.datum301.translatedRoot
  t1 := Elkies28.K28Q023.datum302.translatedRoot
  t2 := Elkies28.K28Q023.datum303.translatedRoot
  exponent := Elkies28.K28Q023.datum301.exponent
  root0 := Elkies28.K28Q023.datum301.root
  root1 := Elkies28.K28Q023.datum302.root
  root2 := Elkies28.K28Q023.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138141)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26918, by decide⟩ ⟨26919, by decide⟩ ⟨26920, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138141) = [(26918, 2), (26919, 2), (26920, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum301 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum302 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum303 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum301 (mem134 Elkies28.K28Q023.datum301 hm0) ⟨26918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum302 (mem134 Elkies28.K28Q023.datum302 hm1) ⟨26919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum303 (mem134 Elkies28.K28Q023.datum303 hm2) ⟨26920, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138141

namespace Row138142
local instance : Fact (Nat.Prime 311791) := ⟨Elkies28.K28Q023.datum308.prime⟩
noncomputable def split : SplitData 311791 where
  t0 := Elkies28.K28Q023.datum308.translatedRoot
  t1 := Elkies28.K28Q023.datum309.translatedRoot
  t2 := Elkies28.K28Q023.datum310.translatedRoot
  exponent := Elkies28.K28Q023.datum308.exponent
  root0 := Elkies28.K28Q023.datum308.root
  root1 := Elkies28.K28Q023.datum309.root
  root2 := Elkies28.K28Q023.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138142)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26925, by decide⟩ ⟨26926, by decide⟩ ⟨26927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138142) = [(26925, 2), (26926, 2), (26927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum308 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum309 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum310 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum308 (mem134 Elkies28.K28Q023.datum308 hm0) ⟨26925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum309 (mem134 Elkies28.K28Q023.datum309 hm1) ⟨26926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum310 (mem134 Elkies28.K28Q023.datum310 hm2) ⟨26927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138142

namespace Row138143
local instance : Fact (Nat.Prime 311951) := ⟨Elkies28.K28Q023.datum317.prime⟩
noncomputable def split : SplitData 311951 where
  t0 := Elkies28.K28Q023.datum317.translatedRoot
  t1 := Elkies28.K28Q023.datum318.translatedRoot
  t2 := Elkies28.K28Q023.datum319.translatedRoot
  exponent := Elkies28.K28Q023.datum317.exponent
  root0 := Elkies28.K28Q023.datum317.root
  root1 := Elkies28.K28Q023.datum318.root
  root2 := Elkies28.K28Q023.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138143)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26934, by decide⟩ ⟨26935, by decide⟩ ⟨26936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138143) = [(26934, 2), (26935, 2), (26936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum317 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum318 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum319 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum317 (mem134 Elkies28.K28Q023.datum317 hm0) ⟨26934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum318 (mem134 Elkies28.K28Q023.datum318 hm1) ⟨26935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum319 (mem134 Elkies28.K28Q023.datum319 hm2) ⟨26936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138143

namespace Row138144
local instance : Fact (Nat.Prime 311963) := ⟨Elkies28.K28Q023.datum321.prime⟩
noncomputable def split : SplitData 311963 where
  t0 := Elkies28.K28Q023.datum321.translatedRoot
  t1 := Elkies28.K28Q023.datum322.translatedRoot
  t2 := Elkies28.K28Q023.datum323.translatedRoot
  exponent := Elkies28.K28Q023.datum321.exponent
  root0 := Elkies28.K28Q023.datum321.root
  root1 := Elkies28.K28Q023.datum322.root
  root2 := Elkies28.K28Q023.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138144)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26938, by decide⟩ ⟨26939, by decide⟩ ⟨26940, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138144) = [(26938, 2), (26939, 2), (26940, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum321 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum322 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum323 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum321 (mem134 Elkies28.K28Q023.datum321 hm0) ⟨26938, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum322 (mem134 Elkies28.K28Q023.datum322 hm1) ⟨26939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum323 (mem134 Elkies28.K28Q023.datum323 hm2) ⟨26940, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138144

namespace Row138145
local instance : Fact (Nat.Prime 312203) := ⟨Elkies28.K28Q023.datum333.prime⟩
noncomputable def split : SplitData 312203 where
  t0 := Elkies28.K28Q023.datum333.translatedRoot
  t1 := Elkies28.K28Q023.datum334.translatedRoot
  t2 := Elkies28.K28Q023.datum335.translatedRoot
  exponent := Elkies28.K28Q023.datum333.exponent
  root0 := Elkies28.K28Q023.datum333.root
  root1 := Elkies28.K28Q023.datum334.root
  root2 := Elkies28.K28Q023.datum335.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138145)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26950, by decide⟩ ⟨26951, by decide⟩ ⟨26952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138145) = [(26950, 2), (26951, 2), (26952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum333 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum334 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum335 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum333 (mem134 Elkies28.K28Q023.datum333 hm0) ⟨26950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum334 (mem134 Elkies28.K28Q023.datum334 hm1) ⟨26951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum335 (mem134 Elkies28.K28Q023.datum335 hm2) ⟨26952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138145

namespace Row138146
local instance : Fact (Nat.Prime 312251) := ⟨Elkies28.K28Q023.datum340.prime⟩
noncomputable def split : SplitData 312251 where
  t0 := Elkies28.K28Q023.datum340.translatedRoot
  t1 := Elkies28.K28Q023.datum341.translatedRoot
  t2 := Elkies28.K28Q023.datum342.translatedRoot
  exponent := Elkies28.K28Q023.datum340.exponent
  root0 := Elkies28.K28Q023.datum340.root
  root1 := Elkies28.K28Q023.datum341.root
  root2 := Elkies28.K28Q023.datum342.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138146)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26957, by decide⟩ ⟨26958, by decide⟩ ⟨26959, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138146) = [(26957, 2), (26958, 2), (26959, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum340 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum341 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum342 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum340 (mem134 Elkies28.K28Q023.datum340 hm0) ⟨26957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum341 (mem134 Elkies28.K28Q023.datum341 hm1) ⟨26958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum342 (mem134 Elkies28.K28Q023.datum342 hm2) ⟨26959, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138146

namespace Row138147
local instance : Fact (Nat.Prime 312253) := ⟨Elkies28.K28Q023.datum343.prime⟩
noncomputable def split : SplitData 312253 where
  t0 := Elkies28.K28Q023.datum343.translatedRoot
  t1 := Elkies28.K28Q023.datum344.translatedRoot
  t2 := Elkies28.K28Q023.datum345.translatedRoot
  exponent := Elkies28.K28Q023.datum343.exponent
  root0 := Elkies28.K28Q023.datum343.root
  root1 := Elkies28.K28Q023.datum344.root
  root2 := Elkies28.K28Q023.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138147)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨26960, by decide⟩ ⟨26961, by decide⟩ ⟨26962, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138147) = [(26960, 2), (26961, 2), (26962, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum343 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum344 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q023.datum345 ∈ Elkies28.K28C134.rawData := by simp [Elkies28.K28C134.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q023.datum343 (mem134 Elkies28.K28Q023.datum343 hm0) ⟨26960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum344 (mem134 Elkies28.K28Q023.datum344 hm1) ⟨26961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q023.datum345 (mem134 Elkies28.K28Q023.datum345 hm2) ⟨26962, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138147

def part000 : List (Fin 149155) := [rowFin 138048, rowFin 138049, rowFin 138050, rowFin 138051, rowFin 138052, rowFin 138053, rowFin 138054, rowFin 138055, rowFin 138056, rowFin 138057]

def part001 : List (Fin 149155) := [rowFin 138058, rowFin 138059, rowFin 138060, rowFin 138061, rowFin 138062, rowFin 138063, rowFin 138064, rowFin 138065, rowFin 138066, rowFin 138067]

def part002 : List (Fin 149155) := [rowFin 138068, rowFin 138069, rowFin 138070, rowFin 138071, rowFin 138072, rowFin 138073, rowFin 138074, rowFin 138075, rowFin 138076, rowFin 138077]

def part003 : List (Fin 149155) := [rowFin 138078, rowFin 138079, rowFin 138080, rowFin 138081, rowFin 138082, rowFin 138083, rowFin 138084, rowFin 138085, rowFin 138086, rowFin 138087]

def part004 : List (Fin 149155) := [rowFin 138088, rowFin 138089, rowFin 138090, rowFin 138091, rowFin 138092, rowFin 138093, rowFin 138094, rowFin 138095, rowFin 138096, rowFin 138097]

def part005 : List (Fin 149155) := [rowFin 138098, rowFin 138099, rowFin 138100, rowFin 138101, rowFin 138102, rowFin 138103, rowFin 138104, rowFin 138105, rowFin 138106, rowFin 138107]

def part006 : List (Fin 149155) := [rowFin 138108, rowFin 138109, rowFin 138110, rowFin 138111, rowFin 138112, rowFin 138113, rowFin 138114, rowFin 138115, rowFin 138116, rowFin 138117]

def part007 : List (Fin 149155) := [rowFin 138118, rowFin 138119, rowFin 138120, rowFin 138121, rowFin 138122, rowFin 138123, rowFin 138124, rowFin 138125, rowFin 138126, rowFin 138127]

def part008 : List (Fin 149155) := [rowFin 138128, rowFin 138129, rowFin 138130, rowFin 138131, rowFin 138132, rowFin 138133, rowFin 138134, rowFin 138135, rowFin 138136, rowFin 138137]

def part009 : List (Fin 149155) := [rowFin 138138, rowFin 138139, rowFin 138140, rowFin 138141, rowFin 138142, rowFin 138143, rowFin 138144, rowFin 138145, rowFin 138146, rowFin 138147]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138048.done (And.intro Row138049.done (And.intro Row138050.done (And.intro Row138051.done (And.intro Row138052.done (And.intro Row138053.done (And.intro Row138054.done (And.intro Row138055.done (And.intro Row138056.done (Row138057.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138058.done (And.intro Row138059.done (And.intro Row138060.done (And.intro Row138061.done (And.intro Row138062.done (And.intro Row138063.done (And.intro Row138064.done (And.intro Row138065.done (And.intro Row138066.done (Row138067.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138068.done (And.intro Row138069.done (And.intro Row138070.done (And.intro Row138071.done (And.intro Row138072.done (And.intro Row138073.done (And.intro Row138074.done (And.intro Row138075.done (And.intro Row138076.done (Row138077.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138078.done (And.intro Row138079.done (And.intro Row138080.done (And.intro Row138081.done (And.intro Row138082.done (And.intro Row138083.done (And.intro Row138084.done (And.intro Row138085.done (And.intro Row138086.done (Row138087.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138088.done (And.intro Row138089.done (And.intro Row138090.done (And.intro Row138091.done (And.intro Row138092.done (And.intro Row138093.done (And.intro Row138094.done (And.intro Row138095.done (And.intro Row138096.done (Row138097.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138098.done (And.intro Row138099.done (And.intro Row138100.done (And.intro Row138101.done (And.intro Row138102.done (And.intro Row138103.done (And.intro Row138104.done (And.intro Row138105.done (And.intro Row138106.done (Row138107.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138108.done (And.intro Row138109.done (And.intro Row138110.done (And.intro Row138111.done (And.intro Row138112.done (And.intro Row138113.done (And.intro Row138114.done (And.intro Row138115.done (And.intro Row138116.done (Row138117.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138118.done (And.intro Row138119.done (And.intro Row138120.done (And.intro Row138121.done (And.intro Row138122.done (And.intro Row138123.done (And.intro Row138124.done (And.intro Row138125.done (And.intro Row138126.done (Row138127.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138128.done (And.intro Row138129.done (And.intro Row138130.done (And.intro Row138131.done (And.intro Row138132.done (And.intro Row138133.done (And.intro Row138134.done (And.intro Row138135.done (And.intro Row138136.done (Row138137.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138138.done (And.intro Row138139.done (And.intro Row138140.done (And.intro Row138141.done (And.intro Row138142.done (And.intro Row138143.done (And.intro Row138144.done (And.intro Row138145.done (And.intro Row138146.done (Row138147.done)))))))))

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
end Elkies28.ScalarShards.G045
