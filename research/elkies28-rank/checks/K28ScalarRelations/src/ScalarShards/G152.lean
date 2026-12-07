import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z043

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G152
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem452 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C452.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))

private lemma mem453 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C453.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))

private lemma mem454 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C454.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))

private lemma mem455 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C455.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N007.rawData,
    Elkies28.K28T00N056.rawData, List.mem_append]
  exact (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))

namespace Row148748
local instance : Fact (Nat.Prime 1167139) := ⟨Elkies28.K28Z043.datum041.prime⟩
noncomputable def split : SplitData 1167139 where
  t0 := Elkies28.K28Z043.datum041.translatedRoot
  t1 := Elkies28.K28Z043.datum042.translatedRoot
  t2 := Elkies28.K28Z043.datum043.translatedRoot
  exponent := Elkies28.K28Z043.datum041.exponent
  root0 := Elkies28.K28Z043.datum041.root
  root1 := Elkies28.K28Z043.datum042.root
  root2 := Elkies28.K28Z043.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90458, by decide⟩ ⟨90459, by decide⟩ ⟨90460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148748) = [(90458, 2), (90459, 2), (90460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum041 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum042 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum043 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum041 (mem452 Elkies28.K28Z043.datum041 hm0) ⟨90458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum042 (mem452 Elkies28.K28Z043.datum042 hm1) ⟨90459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum043 (mem452 Elkies28.K28Z043.datum043 hm2) ⟨90460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148748

namespace Row148749
local instance : Fact (Nat.Prime 1167167) := ⟨Elkies28.K28Z043.datum046.prime⟩
noncomputable def split : SplitData 1167167 where
  t0 := Elkies28.K28Z043.datum046.translatedRoot
  t1 := Elkies28.K28Z043.datum047.translatedRoot
  t2 := Elkies28.K28Z043.datum048.translatedRoot
  exponent := Elkies28.K28Z043.datum046.exponent
  root0 := Elkies28.K28Z043.datum046.root
  root1 := Elkies28.K28Z043.datum047.root
  root2 := Elkies28.K28Z043.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90463, by decide⟩ ⟨90464, by decide⟩ ⟨90465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148749) = [(90463, 2), (90464, 2), (90465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum046 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum047 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum048 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum046 (mem452 Elkies28.K28Z043.datum046 hm0) ⟨90463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum047 (mem452 Elkies28.K28Z043.datum047 hm1) ⟨90464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum048 (mem452 Elkies28.K28Z043.datum048 hm2) ⟨90465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148749

namespace Row148750
local instance : Fact (Nat.Prime 1167211) := ⟨Elkies28.K28Z043.datum050.prime⟩
noncomputable def split : SplitData 1167211 where
  t0 := Elkies28.K28Z043.datum050.translatedRoot
  t1 := Elkies28.K28Z043.datum051.translatedRoot
  t2 := Elkies28.K28Z043.datum052.translatedRoot
  exponent := Elkies28.K28Z043.datum050.exponent
  root0 := Elkies28.K28Z043.datum050.root
  root1 := Elkies28.K28Z043.datum051.root
  root2 := Elkies28.K28Z043.datum052.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90467, by decide⟩ ⟨90468, by decide⟩ ⟨90469, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148750) = [(90467, 2), (90468, 2), (90469, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum050 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum051 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum052 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum050 (mem452 Elkies28.K28Z043.datum050 hm0) ⟨90467, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum051 (mem452 Elkies28.K28Z043.datum051 hm1) ⟨90468, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum052 (mem452 Elkies28.K28Z043.datum052 hm2) ⟨90469, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148750

namespace Row148751
local instance : Fact (Nat.Prime 1167307) := ⟨Elkies28.K28Z043.datum056.prime⟩
noncomputable def split : SplitData 1167307 where
  t0 := Elkies28.K28Z043.datum056.translatedRoot
  t1 := Elkies28.K28Z043.datum057.translatedRoot
  t2 := Elkies28.K28Z043.datum058.translatedRoot
  exponent := Elkies28.K28Z043.datum056.exponent
  root0 := Elkies28.K28Z043.datum056.root
  root1 := Elkies28.K28Z043.datum057.root
  root2 := Elkies28.K28Z043.datum058.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90473, by decide⟩ ⟨90474, by decide⟩ ⟨90475, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148751) = [(90473, 2), (90474, 2), (90475, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum056 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum057 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum058 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum056 (mem452 Elkies28.K28Z043.datum056 hm0) ⟨90473, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum057 (mem452 Elkies28.K28Z043.datum057 hm1) ⟨90474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum058 (mem452 Elkies28.K28Z043.datum058 hm2) ⟨90475, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148751

namespace Row148752
local instance : Fact (Nat.Prime 1167317) := ⟨Elkies28.K28Z043.datum059.prime⟩
noncomputable def split : SplitData 1167317 where
  t0 := Elkies28.K28Z043.datum059.translatedRoot
  t1 := Elkies28.K28Z043.datum060.translatedRoot
  t2 := Elkies28.K28Z043.datum061.translatedRoot
  exponent := Elkies28.K28Z043.datum059.exponent
  root0 := Elkies28.K28Z043.datum059.root
  root1 := Elkies28.K28Z043.datum060.root
  root2 := Elkies28.K28Z043.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90476, by decide⟩ ⟨90477, by decide⟩ ⟨90478, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148752) = [(90476, 2), (90477, 2), (90478, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum059 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum060 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum061 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum059 (mem452 Elkies28.K28Z043.datum059 hm0) ⟨90476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum060 (mem452 Elkies28.K28Z043.datum060 hm1) ⟨90477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum061 (mem452 Elkies28.K28Z043.datum061 hm2) ⟨90478, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148752

namespace Row148753
local instance : Fact (Nat.Prime 1167391) := ⟨Elkies28.K28Z043.datum064.prime⟩
noncomputable def split : SplitData 1167391 where
  t0 := Elkies28.K28Z043.datum064.translatedRoot
  t1 := Elkies28.K28Z043.datum065.translatedRoot
  t2 := Elkies28.K28Z043.datum066.translatedRoot
  exponent := Elkies28.K28Z043.datum064.exponent
  root0 := Elkies28.K28Z043.datum064.root
  root1 := Elkies28.K28Z043.datum065.root
  root2 := Elkies28.K28Z043.datum066.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90481, by decide⟩ ⟨90482, by decide⟩ ⟨90483, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148753) = [(90481, 2), (90482, 2), (90483, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum064 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum065 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum066 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum064 (mem452 Elkies28.K28Z043.datum064 hm0) ⟨90481, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum065 (mem452 Elkies28.K28Z043.datum065 hm1) ⟨90482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum066 (mem452 Elkies28.K28Z043.datum066 hm2) ⟨90483, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148753

namespace Row148754
local instance : Fact (Nat.Prime 1167667) := ⟨Elkies28.K28Z043.datum077.prime⟩
noncomputable def split : SplitData 1167667 where
  t0 := Elkies28.K28Z043.datum077.translatedRoot
  t1 := Elkies28.K28Z043.datum078.translatedRoot
  t2 := Elkies28.K28Z043.datum079.translatedRoot
  exponent := Elkies28.K28Z043.datum077.exponent
  root0 := Elkies28.K28Z043.datum077.root
  root1 := Elkies28.K28Z043.datum078.root
  root2 := Elkies28.K28Z043.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90494, by decide⟩ ⟨90495, by decide⟩ ⟨90496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148754) = [(90494, 2), (90495, 2), (90496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum077 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum078 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum079 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum077 (mem452 Elkies28.K28Z043.datum077 hm0) ⟨90494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum078 (mem452 Elkies28.K28Z043.datum078 hm1) ⟨90495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum079 (mem452 Elkies28.K28Z043.datum079 hm2) ⟨90496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148754

namespace Row148755
local instance : Fact (Nat.Prime 1167953) := ⟨Elkies28.K28Z043.datum094.prime⟩
noncomputable def split : SplitData 1167953 where
  t0 := Elkies28.K28Z043.datum094.translatedRoot
  t1 := Elkies28.K28Z043.datum095.translatedRoot
  t2 := Elkies28.K28Z043.datum096.translatedRoot
  exponent := Elkies28.K28Z043.datum094.exponent
  root0 := Elkies28.K28Z043.datum094.root
  root1 := Elkies28.K28Z043.datum095.root
  root2 := Elkies28.K28Z043.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90511, by decide⟩ ⟨90512, by decide⟩ ⟨90513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148755) = [(90511, 2), (90512, 2), (90513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum094 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum095 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum096 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum094 (mem452 Elkies28.K28Z043.datum094 hm0) ⟨90511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum095 (mem452 Elkies28.K28Z043.datum095 hm1) ⟨90512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum096 (mem452 Elkies28.K28Z043.datum096 hm2) ⟨90513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148755

namespace Row148756
local instance : Fact (Nat.Prime 1168007) := ⟨Elkies28.K28Z043.datum099.prime⟩
noncomputable def split : SplitData 1168007 where
  t0 := Elkies28.K28Z043.datum099.translatedRoot
  t1 := Elkies28.K28Z043.datum100.translatedRoot
  t2 := Elkies28.K28Z043.datum101.translatedRoot
  exponent := Elkies28.K28Z043.datum099.exponent
  root0 := Elkies28.K28Z043.datum099.root
  root1 := Elkies28.K28Z043.datum100.root
  root2 := Elkies28.K28Z043.datum101.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90516, by decide⟩ ⟨90517, by decide⟩ ⟨90518, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148756) = [(90516, 2), (90517, 2), (90518, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum099 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum100 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum101 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum099 (mem452 Elkies28.K28Z043.datum099 hm0) ⟨90516, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum100 (mem452 Elkies28.K28Z043.datum100 hm1) ⟨90517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum101 (mem452 Elkies28.K28Z043.datum101 hm2) ⟨90518, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148756

namespace Row148757
local instance : Fact (Nat.Prime 1168133) := ⟨Elkies28.K28Z043.datum103.prime⟩
noncomputable def split : SplitData 1168133 where
  t0 := Elkies28.K28Z043.datum103.translatedRoot
  t1 := Elkies28.K28Z043.datum104.translatedRoot
  t2 := Elkies28.K28Z043.datum105.translatedRoot
  exponent := Elkies28.K28Z043.datum103.exponent
  root0 := Elkies28.K28Z043.datum103.root
  root1 := Elkies28.K28Z043.datum104.root
  root2 := Elkies28.K28Z043.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90520, by decide⟩ ⟨90521, by decide⟩ ⟨90522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148757) = [(90520, 2), (90521, 2), (90522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum103 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum104 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum105 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum103 (mem452 Elkies28.K28Z043.datum103 hm0) ⟨90520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum104 (mem452 Elkies28.K28Z043.datum104 hm1) ⟨90521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum105 (mem452 Elkies28.K28Z043.datum105 hm2) ⟨90522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148757

namespace Row148758
local instance : Fact (Nat.Prime 1168169) := ⟨Elkies28.K28Z043.datum106.prime⟩
noncomputable def split : SplitData 1168169 where
  t0 := Elkies28.K28Z043.datum106.translatedRoot
  t1 := Elkies28.K28Z043.datum107.translatedRoot
  t2 := Elkies28.K28Z043.datum108.translatedRoot
  exponent := Elkies28.K28Z043.datum106.exponent
  root0 := Elkies28.K28Z043.datum106.root
  root1 := Elkies28.K28Z043.datum107.root
  root2 := Elkies28.K28Z043.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90523, by decide⟩ ⟨90524, by decide⟩ ⟨90525, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148758) = [(90523, 2), (90524, 2), (90525, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum106 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum107 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum108 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum106 (mem452 Elkies28.K28Z043.datum106 hm0) ⟨90523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum107 (mem452 Elkies28.K28Z043.datum107 hm1) ⟨90524, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum108 (mem452 Elkies28.K28Z043.datum108 hm2) ⟨90525, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148758

namespace Row148759
local instance : Fact (Nat.Prime 1168183) := ⟨Elkies28.K28Z043.datum109.prime⟩
noncomputable def split : SplitData 1168183 where
  t0 := Elkies28.K28Z043.datum109.translatedRoot
  t1 := Elkies28.K28Z043.datum110.translatedRoot
  t2 := Elkies28.K28Z043.datum111.translatedRoot
  exponent := Elkies28.K28Z043.datum109.exponent
  root0 := Elkies28.K28Z043.datum109.root
  root1 := Elkies28.K28Z043.datum110.root
  root2 := Elkies28.K28Z043.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90526, by decide⟩ ⟨90527, by decide⟩ ⟨90528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148759) = [(90526, 2), (90527, 2), (90528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum109 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum110 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum111 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum109 (mem452 Elkies28.K28Z043.datum109 hm0) ⟨90526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum110 (mem452 Elkies28.K28Z043.datum110 hm1) ⟨90527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum111 (mem452 Elkies28.K28Z043.datum111 hm2) ⟨90528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148759

namespace Row148760
local instance : Fact (Nat.Prime 1168241) := ⟨Elkies28.K28Z043.datum113.prime⟩
noncomputable def split : SplitData 1168241 where
  t0 := Elkies28.K28Z043.datum113.translatedRoot
  t1 := Elkies28.K28Z043.datum114.translatedRoot
  t2 := Elkies28.K28Z043.datum115.translatedRoot
  exponent := Elkies28.K28Z043.datum113.exponent
  root0 := Elkies28.K28Z043.datum113.root
  root1 := Elkies28.K28Z043.datum114.root
  root2 := Elkies28.K28Z043.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90530, by decide⟩ ⟨90531, by decide⟩ ⟨90532, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148760) = [(90530, 2), (90531, 2), (90532, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum113 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum114 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum115 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum113 (mem452 Elkies28.K28Z043.datum113 hm0) ⟨90530, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum114 (mem452 Elkies28.K28Z043.datum114 hm1) ⟨90531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum115 (mem452 Elkies28.K28Z043.datum115 hm2) ⟨90532, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148760

namespace Row148761
local instance : Fact (Nat.Prime 1168247) := ⟨Elkies28.K28Z043.datum117.prime⟩
noncomputable def split : SplitData 1168247 where
  t0 := Elkies28.K28Z043.datum117.translatedRoot
  t1 := Elkies28.K28Z043.datum118.translatedRoot
  t2 := Elkies28.K28Z043.datum119.translatedRoot
  exponent := Elkies28.K28Z043.datum117.exponent
  root0 := Elkies28.K28Z043.datum117.root
  root1 := Elkies28.K28Z043.datum118.root
  root2 := Elkies28.K28Z043.datum119.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90534, by decide⟩ ⟨90535, by decide⟩ ⟨90536, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148761) = [(90534, 2), (90535, 2), (90536, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum117 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum118 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum119 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum117 (mem452 Elkies28.K28Z043.datum117 hm0) ⟨90534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum118 (mem452 Elkies28.K28Z043.datum118 hm1) ⟨90535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum119 (mem452 Elkies28.K28Z043.datum119 hm2) ⟨90536, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148761

namespace Row148762
local instance : Fact (Nat.Prime 1168361) := ⟨Elkies28.K28Z043.datum123.prime⟩
noncomputable def split : SplitData 1168361 where
  t0 := Elkies28.K28Z043.datum123.translatedRoot
  t1 := Elkies28.K28Z043.datum124.translatedRoot
  t2 := Elkies28.K28Z043.datum125.translatedRoot
  exponent := Elkies28.K28Z043.datum123.exponent
  root0 := Elkies28.K28Z043.datum123.root
  root1 := Elkies28.K28Z043.datum124.root
  root2 := Elkies28.K28Z043.datum125.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90540, by decide⟩ ⟨90541, by decide⟩ ⟨90542, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148762) = [(90540, 2), (90541, 2), (90542, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum123 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum124 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum125 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum123 (mem452 Elkies28.K28Z043.datum123 hm0) ⟨90540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum124 (mem452 Elkies28.K28Z043.datum124 hm1) ⟨90541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum125 (mem452 Elkies28.K28Z043.datum125 hm2) ⟨90542, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148762

namespace Row148763
local instance : Fact (Nat.Prime 1168403) := ⟨Elkies28.K28Z043.datum126.prime⟩
noncomputable def split : SplitData 1168403 where
  t0 := Elkies28.K28Z043.datum126.translatedRoot
  t1 := Elkies28.K28Z043.datum127.translatedRoot
  t2 := Elkies28.K28Z043.datum128.translatedRoot
  exponent := Elkies28.K28Z043.datum126.exponent
  root0 := Elkies28.K28Z043.datum126.root
  root1 := Elkies28.K28Z043.datum127.root
  root2 := Elkies28.K28Z043.datum128.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90543, by decide⟩ ⟨90544, by decide⟩ ⟨90545, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148763) = [(90543, 2), (90544, 2), (90545, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum126 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum127 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum128 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum126 (mem452 Elkies28.K28Z043.datum126 hm0) ⟨90543, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum127 (mem452 Elkies28.K28Z043.datum127 hm1) ⟨90544, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum128 (mem452 Elkies28.K28Z043.datum128 hm2) ⟨90545, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148763

namespace Row148764
local instance : Fact (Nat.Prime 1168451) := ⟨Elkies28.K28Z043.datum130.prime⟩
noncomputable def split : SplitData 1168451 where
  t0 := Elkies28.K28Z043.datum130.translatedRoot
  t1 := Elkies28.K28Z043.datum131.translatedRoot
  t2 := Elkies28.K28Z043.datum132.translatedRoot
  exponent := Elkies28.K28Z043.datum130.exponent
  root0 := Elkies28.K28Z043.datum130.root
  root1 := Elkies28.K28Z043.datum131.root
  root2 := Elkies28.K28Z043.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90547, by decide⟩ ⟨90548, by decide⟩ ⟨90549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148764) = [(90547, 2), (90548, 2), (90549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum130 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum131 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum132 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum130 (mem452 Elkies28.K28Z043.datum130 hm0) ⟨90547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum131 (mem452 Elkies28.K28Z043.datum131 hm1) ⟨90548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum132 (mem452 Elkies28.K28Z043.datum132 hm2) ⟨90549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148764

namespace Row148765
local instance : Fact (Nat.Prime 1168537) := ⟨Elkies28.K28Z043.datum137.prime⟩
noncomputable def split : SplitData 1168537 where
  t0 := Elkies28.K28Z043.datum137.translatedRoot
  t1 := Elkies28.K28Z043.datum138.translatedRoot
  t2 := Elkies28.K28Z043.datum139.translatedRoot
  exponent := Elkies28.K28Z043.datum137.exponent
  root0 := Elkies28.K28Z043.datum137.root
  root1 := Elkies28.K28Z043.datum138.root
  root2 := Elkies28.K28Z043.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90554, by decide⟩ ⟨90555, by decide⟩ ⟨90556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148765) = [(90554, 2), (90555, 2), (90556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum137 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum138 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum139 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum137 (mem452 Elkies28.K28Z043.datum137 hm0) ⟨90554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum138 (mem452 Elkies28.K28Z043.datum138 hm1) ⟨90555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum139 (mem452 Elkies28.K28Z043.datum139 hm2) ⟨90556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148765

namespace Row148766
local instance : Fact (Nat.Prime 1168831) := ⟨Elkies28.K28Z043.datum146.prime⟩
noncomputable def split : SplitData 1168831 where
  t0 := Elkies28.K28Z043.datum146.translatedRoot
  t1 := Elkies28.K28Z043.datum147.translatedRoot
  t2 := Elkies28.K28Z043.datum148.translatedRoot
  exponent := Elkies28.K28Z043.datum146.exponent
  root0 := Elkies28.K28Z043.datum146.root
  root1 := Elkies28.K28Z043.datum147.root
  root2 := Elkies28.K28Z043.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90563, by decide⟩ ⟨90564, by decide⟩ ⟨90565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148766) = [(90563, 2), (90564, 2), (90565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum146 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum147 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum148 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum146 (mem452 Elkies28.K28Z043.datum146 hm0) ⟨90563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum147 (mem452 Elkies28.K28Z043.datum147 hm1) ⟨90564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum148 (mem452 Elkies28.K28Z043.datum148 hm2) ⟨90565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148766

namespace Row148767
local instance : Fact (Nat.Prime 1168969) := ⟨Elkies28.K28Z043.datum157.prime⟩
noncomputable def split : SplitData 1168969 where
  t0 := Elkies28.K28Z043.datum157.translatedRoot
  t1 := Elkies28.K28Z043.datum158.translatedRoot
  t2 := Elkies28.K28Z043.datum159.translatedRoot
  exponent := Elkies28.K28Z043.datum157.exponent
  root0 := Elkies28.K28Z043.datum157.root
  root1 := Elkies28.K28Z043.datum158.root
  root2 := Elkies28.K28Z043.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90574, by decide⟩ ⟨90575, by decide⟩ ⟨90576, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148767) = [(90574, 2), (90575, 2), (90576, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum157 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum158 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum159 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum157 (mem452 Elkies28.K28Z043.datum157 hm0) ⟨90574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum158 (mem452 Elkies28.K28Z043.datum158 hm1) ⟨90575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum159 (mem452 Elkies28.K28Z043.datum159 hm2) ⟨90576, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148767

namespace Row148768
local instance : Fact (Nat.Prime 1168997) := ⟨Elkies28.K28Z043.datum161.prime⟩
noncomputable def split : SplitData 1168997 where
  t0 := Elkies28.K28Z043.datum161.translatedRoot
  t1 := Elkies28.K28Z043.datum162.translatedRoot
  t2 := Elkies28.K28Z043.datum163.translatedRoot
  exponent := Elkies28.K28Z043.datum161.exponent
  root0 := Elkies28.K28Z043.datum161.root
  root1 := Elkies28.K28Z043.datum162.root
  root2 := Elkies28.K28Z043.datum163.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90578, by decide⟩ ⟨90579, by decide⟩ ⟨90580, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148768) = [(90578, 2), (90579, 2), (90580, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum161 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum162 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum163 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum161 (mem452 Elkies28.K28Z043.datum161 hm0) ⟨90578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum162 (mem452 Elkies28.K28Z043.datum162 hm1) ⟨90579, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum163 (mem452 Elkies28.K28Z043.datum163 hm2) ⟨90580, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148768

namespace Row148769
local instance : Fact (Nat.Prime 1169011) := ⟨Elkies28.K28Z043.datum164.prime⟩
noncomputable def split : SplitData 1169011 where
  t0 := Elkies28.K28Z043.datum164.translatedRoot
  t1 := Elkies28.K28Z043.datum165.translatedRoot
  t2 := Elkies28.K28Z043.datum166.translatedRoot
  exponent := Elkies28.K28Z043.datum164.exponent
  root0 := Elkies28.K28Z043.datum164.root
  root1 := Elkies28.K28Z043.datum165.root
  root2 := Elkies28.K28Z043.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90581, by decide⟩ ⟨90582, by decide⟩ ⟨90583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148769) = [(90581, 2), (90582, 2), (90583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum164 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum165 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum166 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum164 (mem452 Elkies28.K28Z043.datum164 hm0) ⟨90581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum165 (mem452 Elkies28.K28Z043.datum165 hm1) ⟨90582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum166 (mem452 Elkies28.K28Z043.datum166 hm2) ⟨90583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148769

namespace Row148770
local instance : Fact (Nat.Prime 1169191) := ⟨Elkies28.K28Z043.datum174.prime⟩
noncomputable def split : SplitData 1169191 where
  t0 := Elkies28.K28Z043.datum174.translatedRoot
  t1 := Elkies28.K28Z043.datum175.translatedRoot
  t2 := Elkies28.K28Z043.datum176.translatedRoot
  exponent := Elkies28.K28Z043.datum174.exponent
  root0 := Elkies28.K28Z043.datum174.root
  root1 := Elkies28.K28Z043.datum175.root
  root2 := Elkies28.K28Z043.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90591, by decide⟩ ⟨90592, by decide⟩ ⟨90593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148770) = [(90591, 2), (90592, 2), (90593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum174 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum175 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum176 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum174 (mem452 Elkies28.K28Z043.datum174 hm0) ⟨90591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum175 (mem452 Elkies28.K28Z043.datum175 hm1) ⟨90592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum176 (mem452 Elkies28.K28Z043.datum176 hm2) ⟨90593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148770

namespace Row148771
local instance : Fact (Nat.Prime 1169353) := ⟨Elkies28.K28Z043.datum182.prime⟩
noncomputable def split : SplitData 1169353 where
  t0 := Elkies28.K28Z043.datum182.translatedRoot
  t1 := Elkies28.K28Z043.datum183.translatedRoot
  t2 := Elkies28.K28Z043.datum184.translatedRoot
  exponent := Elkies28.K28Z043.datum182.exponent
  root0 := Elkies28.K28Z043.datum182.root
  root1 := Elkies28.K28Z043.datum183.root
  root2 := Elkies28.K28Z043.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90599, by decide⟩ ⟨90600, by decide⟩ ⟨90601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148771) = [(90599, 2), (90600, 2), (90601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum182 ∈ Elkies28.K28C452.rawData := by simp [Elkies28.K28C452.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum183 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum184 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum182 (mem452 Elkies28.K28Z043.datum182 hm0) ⟨90599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum183 (mem453 Elkies28.K28Z043.datum183 hm1) ⟨90600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum184 (mem453 Elkies28.K28Z043.datum184 hm2) ⟨90601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148771

namespace Row148772
local instance : Fact (Nat.Prime 1169473) := ⟨Elkies28.K28Z043.datum190.prime⟩
noncomputable def split : SplitData 1169473 where
  t0 := Elkies28.K28Z043.datum190.translatedRoot
  t1 := Elkies28.K28Z043.datum191.translatedRoot
  t2 := Elkies28.K28Z043.datum192.translatedRoot
  exponent := Elkies28.K28Z043.datum190.exponent
  root0 := Elkies28.K28Z043.datum190.root
  root1 := Elkies28.K28Z043.datum191.root
  root2 := Elkies28.K28Z043.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90607, by decide⟩ ⟨90608, by decide⟩ ⟨90609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148772) = [(90607, 2), (90608, 2), (90609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum190 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum191 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum192 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum190 (mem453 Elkies28.K28Z043.datum190 hm0) ⟨90607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum191 (mem453 Elkies28.K28Z043.datum191 hm1) ⟨90608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum192 (mem453 Elkies28.K28Z043.datum192 hm2) ⟨90609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148772

namespace Row148773
local instance : Fact (Nat.Prime 1169521) := ⟨Elkies28.K28Z043.datum194.prime⟩
noncomputable def split : SplitData 1169521 where
  t0 := Elkies28.K28Z043.datum194.translatedRoot
  t1 := Elkies28.K28Z043.datum195.translatedRoot
  t2 := Elkies28.K28Z043.datum196.translatedRoot
  exponent := Elkies28.K28Z043.datum194.exponent
  root0 := Elkies28.K28Z043.datum194.root
  root1 := Elkies28.K28Z043.datum195.root
  root2 := Elkies28.K28Z043.datum196.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90611, by decide⟩ ⟨90612, by decide⟩ ⟨90613, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148773) = [(90611, 2), (90612, 2), (90613, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum194 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum195 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum196 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum194 (mem453 Elkies28.K28Z043.datum194 hm0) ⟨90611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum195 (mem453 Elkies28.K28Z043.datum195 hm1) ⟨90612, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum196 (mem453 Elkies28.K28Z043.datum196 hm2) ⟨90613, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148773

namespace Row148774
local instance : Fact (Nat.Prime 1170193) := ⟨Elkies28.K28Z043.datum224.prime⟩
noncomputable def split : SplitData 1170193 where
  t0 := Elkies28.K28Z043.datum224.translatedRoot
  t1 := Elkies28.K28Z043.datum225.translatedRoot
  t2 := Elkies28.K28Z043.datum226.translatedRoot
  exponent := Elkies28.K28Z043.datum224.exponent
  root0 := Elkies28.K28Z043.datum224.root
  root1 := Elkies28.K28Z043.datum225.root
  root2 := Elkies28.K28Z043.datum226.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90641, by decide⟩ ⟨90642, by decide⟩ ⟨90643, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148774) = [(90641, 2), (90642, 2), (90643, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum224 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum225 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum226 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum224 (mem453 Elkies28.K28Z043.datum224 hm0) ⟨90641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum225 (mem453 Elkies28.K28Z043.datum225 hm1) ⟨90642, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum226 (mem453 Elkies28.K28Z043.datum226 hm2) ⟨90643, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148774

namespace Row148775
local instance : Fact (Nat.Prime 1170209) := ⟨Elkies28.K28Z043.datum228.prime⟩
noncomputable def split : SplitData 1170209 where
  t0 := Elkies28.K28Z043.datum228.translatedRoot
  t1 := Elkies28.K28Z043.datum229.translatedRoot
  t2 := Elkies28.K28Z043.datum230.translatedRoot
  exponent := Elkies28.K28Z043.datum228.exponent
  root0 := Elkies28.K28Z043.datum228.root
  root1 := Elkies28.K28Z043.datum229.root
  root2 := Elkies28.K28Z043.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90645, by decide⟩ ⟨90646, by decide⟩ ⟨90647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148775) = [(90645, 2), (90646, 2), (90647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum228 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum229 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum230 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum228 (mem453 Elkies28.K28Z043.datum228 hm0) ⟨90645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum229 (mem453 Elkies28.K28Z043.datum229 hm1) ⟨90646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum230 (mem453 Elkies28.K28Z043.datum230 hm2) ⟨90647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148775

namespace Row148776
local instance : Fact (Nat.Prime 1170251) := ⟨Elkies28.K28Z043.datum231.prime⟩
noncomputable def split : SplitData 1170251 where
  t0 := Elkies28.K28Z043.datum231.translatedRoot
  t1 := Elkies28.K28Z043.datum232.translatedRoot
  t2 := Elkies28.K28Z043.datum233.translatedRoot
  exponent := Elkies28.K28Z043.datum231.exponent
  root0 := Elkies28.K28Z043.datum231.root
  root1 := Elkies28.K28Z043.datum232.root
  root2 := Elkies28.K28Z043.datum233.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90648, by decide⟩ ⟨90649, by decide⟩ ⟨90650, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148776) = [(90648, 2), (90649, 2), (90650, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum231 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum232 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum233 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum231 (mem453 Elkies28.K28Z043.datum231 hm0) ⟨90648, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum232 (mem453 Elkies28.K28Z043.datum232 hm1) ⟨90649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum233 (mem453 Elkies28.K28Z043.datum233 hm2) ⟨90650, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148776

namespace Row148777
local instance : Fact (Nat.Prime 1170317) := ⟨Elkies28.K28Z043.datum237.prime⟩
noncomputable def split : SplitData 1170317 where
  t0 := Elkies28.K28Z043.datum237.translatedRoot
  t1 := Elkies28.K28Z043.datum238.translatedRoot
  t2 := Elkies28.K28Z043.datum239.translatedRoot
  exponent := Elkies28.K28Z043.datum237.exponent
  root0 := Elkies28.K28Z043.datum237.root
  root1 := Elkies28.K28Z043.datum238.root
  root2 := Elkies28.K28Z043.datum239.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90654, by decide⟩ ⟨90655, by decide⟩ ⟨90656, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148777) = [(90654, 2), (90655, 2), (90656, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum237 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum238 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum239 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum237 (mem453 Elkies28.K28Z043.datum237 hm0) ⟨90654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum238 (mem453 Elkies28.K28Z043.datum238 hm1) ⟨90655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum239 (mem453 Elkies28.K28Z043.datum239 hm2) ⟨90656, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148777

namespace Row148778
local instance : Fact (Nat.Prime 1170443) := ⟨Elkies28.K28Z043.datum242.prime⟩
noncomputable def split : SplitData 1170443 where
  t0 := Elkies28.K28Z043.datum242.translatedRoot
  t1 := Elkies28.K28Z043.datum243.translatedRoot
  t2 := Elkies28.K28Z043.datum244.translatedRoot
  exponent := Elkies28.K28Z043.datum242.exponent
  root0 := Elkies28.K28Z043.datum242.root
  root1 := Elkies28.K28Z043.datum243.root
  root2 := Elkies28.K28Z043.datum244.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90659, by decide⟩ ⟨90660, by decide⟩ ⟨90661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148778) = [(90659, 2), (90660, 2), (90661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum242 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum243 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum244 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum242 (mem453 Elkies28.K28Z043.datum242 hm0) ⟨90659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum243 (mem453 Elkies28.K28Z043.datum243 hm1) ⟨90660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum244 (mem453 Elkies28.K28Z043.datum244 hm2) ⟨90661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148778

namespace Row148779
local instance : Fact (Nat.Prime 1170461) := ⟨Elkies28.K28Z043.datum246.prime⟩
noncomputable def split : SplitData 1170461 where
  t0 := Elkies28.K28Z043.datum246.translatedRoot
  t1 := Elkies28.K28Z043.datum247.translatedRoot
  t2 := Elkies28.K28Z043.datum248.translatedRoot
  exponent := Elkies28.K28Z043.datum246.exponent
  root0 := Elkies28.K28Z043.datum246.root
  root1 := Elkies28.K28Z043.datum247.root
  root2 := Elkies28.K28Z043.datum248.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90663, by decide⟩ ⟨90664, by decide⟩ ⟨90665, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148779) = [(90663, 2), (90664, 2), (90665, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum246 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum247 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum248 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum246 (mem453 Elkies28.K28Z043.datum246 hm0) ⟨90663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum247 (mem453 Elkies28.K28Z043.datum247 hm1) ⟨90664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum248 (mem453 Elkies28.K28Z043.datum248 hm2) ⟨90665, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148779

namespace Row148780
local instance : Fact (Nat.Prime 1170517) := ⟨Elkies28.K28Z043.datum250.prime⟩
noncomputable def split : SplitData 1170517 where
  t0 := Elkies28.K28Z043.datum250.translatedRoot
  t1 := Elkies28.K28Z043.datum251.translatedRoot
  t2 := Elkies28.K28Z043.datum252.translatedRoot
  exponent := Elkies28.K28Z043.datum250.exponent
  root0 := Elkies28.K28Z043.datum250.root
  root1 := Elkies28.K28Z043.datum251.root
  root2 := Elkies28.K28Z043.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90667, by decide⟩ ⟨90668, by decide⟩ ⟨90669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148780) = [(90667, 2), (90668, 2), (90669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum250 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum251 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum252 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum250 (mem453 Elkies28.K28Z043.datum250 hm0) ⟨90667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum251 (mem453 Elkies28.K28Z043.datum251 hm1) ⟨90668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum252 (mem453 Elkies28.K28Z043.datum252 hm2) ⟨90669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148780

namespace Row148781
local instance : Fact (Nat.Prime 1170593) := ⟨Elkies28.K28Z043.datum255.prime⟩
noncomputable def split : SplitData 1170593 where
  t0 := Elkies28.K28Z043.datum255.translatedRoot
  t1 := Elkies28.K28Z043.datum256.translatedRoot
  t2 := Elkies28.K28Z043.datum257.translatedRoot
  exponent := Elkies28.K28Z043.datum255.exponent
  root0 := Elkies28.K28Z043.datum255.root
  root1 := Elkies28.K28Z043.datum256.root
  root2 := Elkies28.K28Z043.datum257.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90672, by decide⟩ ⟨90673, by decide⟩ ⟨90674, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148781) = [(90672, 2), (90673, 2), (90674, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum255 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum256 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum257 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum255 (mem453 Elkies28.K28Z043.datum255 hm0) ⟨90672, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum256 (mem453 Elkies28.K28Z043.datum256 hm1) ⟨90673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum257 (mem453 Elkies28.K28Z043.datum257 hm2) ⟨90674, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148781

namespace Row148782
local instance : Fact (Nat.Prime 1170649) := ⟨Elkies28.K28Z043.datum261.prime⟩
noncomputable def split : SplitData 1170649 where
  t0 := Elkies28.K28Z043.datum261.translatedRoot
  t1 := Elkies28.K28Z043.datum262.translatedRoot
  t2 := Elkies28.K28Z043.datum263.translatedRoot
  exponent := Elkies28.K28Z043.datum261.exponent
  root0 := Elkies28.K28Z043.datum261.root
  root1 := Elkies28.K28Z043.datum262.root
  root2 := Elkies28.K28Z043.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90678, by decide⟩ ⟨90679, by decide⟩ ⟨90680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148782) = [(90678, 2), (90679, 2), (90680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum261 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum262 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum263 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum261 (mem453 Elkies28.K28Z043.datum261 hm0) ⟨90678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum262 (mem453 Elkies28.K28Z043.datum262 hm1) ⟨90679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum263 (mem453 Elkies28.K28Z043.datum263 hm2) ⟨90680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148782

namespace Row148783
local instance : Fact (Nat.Prime 1170941) := ⟨Elkies28.K28Z043.datum277.prime⟩
noncomputable def split : SplitData 1170941 where
  t0 := Elkies28.K28Z043.datum277.translatedRoot
  t1 := Elkies28.K28Z043.datum278.translatedRoot
  t2 := Elkies28.K28Z043.datum279.translatedRoot
  exponent := Elkies28.K28Z043.datum277.exponent
  root0 := Elkies28.K28Z043.datum277.root
  root1 := Elkies28.K28Z043.datum278.root
  root2 := Elkies28.K28Z043.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90694, by decide⟩ ⟨90695, by decide⟩ ⟨90696, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148783) = [(90694, 2), (90695, 2), (90696, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum277 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum278 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum279 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum277 (mem453 Elkies28.K28Z043.datum277 hm0) ⟨90694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum278 (mem453 Elkies28.K28Z043.datum278 hm1) ⟨90695, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum279 (mem453 Elkies28.K28Z043.datum279 hm2) ⟨90696, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148783

namespace Row148784
local instance : Fact (Nat.Prime 1171031) := ⟨Elkies28.K28Z043.datum283.prime⟩
noncomputable def split : SplitData 1171031 where
  t0 := Elkies28.K28Z043.datum283.translatedRoot
  t1 := Elkies28.K28Z043.datum284.translatedRoot
  t2 := Elkies28.K28Z043.datum285.translatedRoot
  exponent := Elkies28.K28Z043.datum283.exponent
  root0 := Elkies28.K28Z043.datum283.root
  root1 := Elkies28.K28Z043.datum284.root
  root2 := Elkies28.K28Z043.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90700, by decide⟩ ⟨90701, by decide⟩ ⟨90702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148784) = [(90700, 2), (90701, 2), (90702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum283 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum284 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum285 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum283 (mem453 Elkies28.K28Z043.datum283 hm0) ⟨90700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum284 (mem453 Elkies28.K28Z043.datum284 hm1) ⟨90701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum285 (mem453 Elkies28.K28Z043.datum285 hm2) ⟨90702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148784

namespace Row148785
local instance : Fact (Nat.Prime 1171117) := ⟨Elkies28.K28Z043.datum292.prime⟩
noncomputable def split : SplitData 1171117 where
  t0 := Elkies28.K28Z043.datum292.translatedRoot
  t1 := Elkies28.K28Z043.datum293.translatedRoot
  t2 := Elkies28.K28Z043.datum294.translatedRoot
  exponent := Elkies28.K28Z043.datum292.exponent
  root0 := Elkies28.K28Z043.datum292.root
  root1 := Elkies28.K28Z043.datum293.root
  root2 := Elkies28.K28Z043.datum294.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90709, by decide⟩ ⟨90710, by decide⟩ ⟨90711, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148785) = [(90709, 2), (90710, 2), (90711, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum292 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum293 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum294 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum292 (mem453 Elkies28.K28Z043.datum292 hm0) ⟨90709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum293 (mem453 Elkies28.K28Z043.datum293 hm1) ⟨90710, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum294 (mem453 Elkies28.K28Z043.datum294 hm2) ⟨90711, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148785

namespace Row148786
local instance : Fact (Nat.Prime 1171529) := ⟨Elkies28.K28Z043.datum311.prime⟩
noncomputable def split : SplitData 1171529 where
  t0 := Elkies28.K28Z043.datum311.translatedRoot
  t1 := Elkies28.K28Z043.datum312.translatedRoot
  t2 := Elkies28.K28Z043.datum313.translatedRoot
  exponent := Elkies28.K28Z043.datum311.exponent
  root0 := Elkies28.K28Z043.datum311.root
  root1 := Elkies28.K28Z043.datum312.root
  root2 := Elkies28.K28Z043.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90728, by decide⟩ ⟨90729, by decide⟩ ⟨90730, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148786) = [(90728, 2), (90729, 2), (90730, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum311 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum312 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum313 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum311 (mem453 Elkies28.K28Z043.datum311 hm0) ⟨90728, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum312 (mem453 Elkies28.K28Z043.datum312 hm1) ⟨90729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum313 (mem453 Elkies28.K28Z043.datum313 hm2) ⟨90730, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148786

namespace Row148787
local instance : Fact (Nat.Prime 1171747) := ⟨Elkies28.K28Z043.datum322.prime⟩
noncomputable def split : SplitData 1171747 where
  t0 := Elkies28.K28Z043.datum322.translatedRoot
  t1 := Elkies28.K28Z043.datum323.translatedRoot
  t2 := Elkies28.K28Z043.datum324.translatedRoot
  exponent := Elkies28.K28Z043.datum322.exponent
  root0 := Elkies28.K28Z043.datum322.root
  root1 := Elkies28.K28Z043.datum323.root
  root2 := Elkies28.K28Z043.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90739, by decide⟩ ⟨90740, by decide⟩ ⟨90741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148787) = [(90739, 2), (90740, 2), (90741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum322 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum323 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum324 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum322 (mem453 Elkies28.K28Z043.datum322 hm0) ⟨90739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum323 (mem453 Elkies28.K28Z043.datum323 hm1) ⟨90740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum324 (mem453 Elkies28.K28Z043.datum324 hm2) ⟨90741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148787

namespace Row148788
local instance : Fact (Nat.Prime 1171823) := ⟨Elkies28.K28Z043.datum329.prime⟩
noncomputable def split : SplitData 1171823 where
  t0 := Elkies28.K28Z043.datum329.translatedRoot
  t1 := Elkies28.K28Z043.datum330.translatedRoot
  t2 := Elkies28.K28Z043.datum331.translatedRoot
  exponent := Elkies28.K28Z043.datum329.exponent
  root0 := Elkies28.K28Z043.datum329.root
  root1 := Elkies28.K28Z043.datum330.root
  root2 := Elkies28.K28Z043.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90746, by decide⟩ ⟨90747, by decide⟩ ⟨90748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148788) = [(90746, 2), (90747, 2), (90748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum329 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum330 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum331 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum329 (mem453 Elkies28.K28Z043.datum329 hm0) ⟨90746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum330 (mem453 Elkies28.K28Z043.datum330 hm1) ⟨90747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum331 (mem453 Elkies28.K28Z043.datum331 hm2) ⟨90748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148788

namespace Row148789
local instance : Fact (Nat.Prime 1171921) := ⟨Elkies28.K28Z043.datum334.prime⟩
noncomputable def split : SplitData 1171921 where
  t0 := Elkies28.K28Z043.datum334.translatedRoot
  t1 := Elkies28.K28Z043.datum335.translatedRoot
  t2 := Elkies28.K28Z043.datum336.translatedRoot
  exponent := Elkies28.K28Z043.datum334.exponent
  root0 := Elkies28.K28Z043.datum334.root
  root1 := Elkies28.K28Z043.datum335.root
  root2 := Elkies28.K28Z043.datum336.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90751, by decide⟩ ⟨90752, by decide⟩ ⟨90753, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148789) = [(90751, 2), (90752, 2), (90753, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum334 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum335 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum336 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum334 (mem453 Elkies28.K28Z043.datum334 hm0) ⟨90751, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum335 (mem453 Elkies28.K28Z043.datum335 hm1) ⟨90752, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum336 (mem453 Elkies28.K28Z043.datum336 hm2) ⟨90753, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148789

namespace Row148790
local instance : Fact (Nat.Prime 1171999) := ⟨Elkies28.K28Z043.datum342.prime⟩
noncomputable def split : SplitData 1171999 where
  t0 := Elkies28.K28Z043.datum342.translatedRoot
  t1 := Elkies28.K28Z043.datum343.translatedRoot
  t2 := Elkies28.K28Z043.datum344.translatedRoot
  exponent := Elkies28.K28Z043.datum342.exponent
  root0 := Elkies28.K28Z043.datum342.root
  root1 := Elkies28.K28Z043.datum343.root
  root2 := Elkies28.K28Z043.datum344.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90759, by decide⟩ ⟨90760, by decide⟩ ⟨90761, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148790) = [(90759, 2), (90760, 2), (90761, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum342 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum343 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum344 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum342 (mem453 Elkies28.K28Z043.datum342 hm0) ⟨90759, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum343 (mem453 Elkies28.K28Z043.datum343 hm1) ⟨90760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum344 (mem453 Elkies28.K28Z043.datum344 hm2) ⟨90761, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148790

namespace Row148791
local instance : Fact (Nat.Prime 1172111) := ⟨Elkies28.K28Z043.datum350.prime⟩
noncomputable def split : SplitData 1172111 where
  t0 := Elkies28.K28Z043.datum350.translatedRoot
  t1 := Elkies28.K28Z043.datum351.translatedRoot
  t2 := Elkies28.K28Z043.datum352.translatedRoot
  exponent := Elkies28.K28Z043.datum350.exponent
  root0 := Elkies28.K28Z043.datum350.root
  root1 := Elkies28.K28Z043.datum351.root
  root2 := Elkies28.K28Z043.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90767, by decide⟩ ⟨90768, by decide⟩ ⟨90769, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148791) = [(90767, 2), (90768, 2), (90769, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum350 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum351 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum352 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum350 (mem453 Elkies28.K28Z043.datum350 hm0) ⟨90767, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum351 (mem453 Elkies28.K28Z043.datum351 hm1) ⟨90768, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum352 (mem453 Elkies28.K28Z043.datum352 hm2) ⟨90769, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148791

namespace Row148792
local instance : Fact (Nat.Prime 1172233) := ⟨Elkies28.K28Z043.datum356.prime⟩
noncomputable def split : SplitData 1172233 where
  t0 := Elkies28.K28Z043.datum356.translatedRoot
  t1 := Elkies28.K28Z043.datum357.translatedRoot
  t2 := Elkies28.K28Z043.datum358.translatedRoot
  exponent := Elkies28.K28Z043.datum356.exponent
  root0 := Elkies28.K28Z043.datum356.root
  root1 := Elkies28.K28Z043.datum357.root
  root2 := Elkies28.K28Z043.datum358.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90773, by decide⟩ ⟨90774, by decide⟩ ⟨90775, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148792) = [(90773, 2), (90774, 2), (90775, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum356 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum357 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum358 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum356 (mem453 Elkies28.K28Z043.datum356 hm0) ⟨90773, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum357 (mem453 Elkies28.K28Z043.datum357 hm1) ⟨90774, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum358 (mem453 Elkies28.K28Z043.datum358 hm2) ⟨90775, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148792

namespace Row148793
local instance : Fact (Nat.Prime 1172443) := ⟨Elkies28.K28Z043.datum368.prime⟩
noncomputable def split : SplitData 1172443 where
  t0 := Elkies28.K28Z043.datum368.translatedRoot
  t1 := Elkies28.K28Z043.datum369.translatedRoot
  t2 := Elkies28.K28Z043.datum370.translatedRoot
  exponent := Elkies28.K28Z043.datum368.exponent
  root0 := Elkies28.K28Z043.datum368.root
  root1 := Elkies28.K28Z043.datum369.root
  root2 := Elkies28.K28Z043.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90785, by decide⟩ ⟨90786, by decide⟩ ⟨90787, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148793) = [(90785, 2), (90786, 2), (90787, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum368 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum369 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum370 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum368 (mem453 Elkies28.K28Z043.datum368 hm0) ⟨90785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum369 (mem453 Elkies28.K28Z043.datum369 hm1) ⟨90786, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum370 (mem453 Elkies28.K28Z043.datum370 hm2) ⟨90787, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148793

namespace Row148794
local instance : Fact (Nat.Prime 1172531) := ⟨Elkies28.K28Z043.datum374.prime⟩
noncomputable def split : SplitData 1172531 where
  t0 := Elkies28.K28Z043.datum374.translatedRoot
  t1 := Elkies28.K28Z043.datum375.translatedRoot
  t2 := Elkies28.K28Z043.datum376.translatedRoot
  exponent := Elkies28.K28Z043.datum374.exponent
  root0 := Elkies28.K28Z043.datum374.root
  root1 := Elkies28.K28Z043.datum375.root
  root2 := Elkies28.K28Z043.datum376.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90791, by decide⟩ ⟨90792, by decide⟩ ⟨90793, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148794) = [(90791, 2), (90792, 2), (90793, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum374 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum375 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum376 ∈ Elkies28.K28C453.rawData := by simp [Elkies28.K28C453.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum374 (mem453 Elkies28.K28Z043.datum374 hm0) ⟨90791, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum375 (mem453 Elkies28.K28Z043.datum375 hm1) ⟨90792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum376 (mem453 Elkies28.K28Z043.datum376 hm2) ⟨90793, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148794

namespace Row148795
local instance : Fact (Nat.Prime 1172867) := ⟨Elkies28.K28Z043.datum387.prime⟩
noncomputable def split : SplitData 1172867 where
  t0 := Elkies28.K28Z043.datum387.translatedRoot
  t1 := Elkies28.K28Z043.datum388.translatedRoot
  t2 := Elkies28.K28Z043.datum389.translatedRoot
  exponent := Elkies28.K28Z043.datum387.exponent
  root0 := Elkies28.K28Z043.datum387.root
  root1 := Elkies28.K28Z043.datum388.root
  root2 := Elkies28.K28Z043.datum389.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90804, by decide⟩ ⟨90805, by decide⟩ ⟨90806, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148795) = [(90804, 2), (90805, 2), (90806, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum387 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum388 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum389 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum387 (mem454 Elkies28.K28Z043.datum387 hm0) ⟨90804, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum388 (mem454 Elkies28.K28Z043.datum388 hm1) ⟨90805, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum389 (mem454 Elkies28.K28Z043.datum389 hm2) ⟨90806, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148795

namespace Row148796
local instance : Fact (Nat.Prime 1172921) := ⟨Elkies28.K28Z043.datum392.prime⟩
noncomputable def split : SplitData 1172921 where
  t0 := Elkies28.K28Z043.datum392.translatedRoot
  t1 := Elkies28.K28Z043.datum393.translatedRoot
  t2 := Elkies28.K28Z043.datum394.translatedRoot
  exponent := Elkies28.K28Z043.datum392.exponent
  root0 := Elkies28.K28Z043.datum392.root
  root1 := Elkies28.K28Z043.datum393.root
  root2 := Elkies28.K28Z043.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90809, by decide⟩ ⟨90810, by decide⟩ ⟨90811, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148796) = [(90809, 2), (90810, 2), (90811, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum392 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum393 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum394 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum392 (mem454 Elkies28.K28Z043.datum392 hm0) ⟨90809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum393 (mem454 Elkies28.K28Z043.datum393 hm1) ⟨90810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum394 (mem454 Elkies28.K28Z043.datum394 hm2) ⟨90811, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148796

namespace Row148797
local instance : Fact (Nat.Prime 1172939) := ⟨Elkies28.K28Z043.datum396.prime⟩
noncomputable def split : SplitData 1172939 where
  t0 := Elkies28.K28Z043.datum396.translatedRoot
  t1 := Elkies28.K28Z043.datum397.translatedRoot
  t2 := Elkies28.K28Z043.datum398.translatedRoot
  exponent := Elkies28.K28Z043.datum396.exponent
  root0 := Elkies28.K28Z043.datum396.root
  root1 := Elkies28.K28Z043.datum397.root
  root2 := Elkies28.K28Z043.datum398.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90813, by decide⟩ ⟨90814, by decide⟩ ⟨90815, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148797) = [(90813, 2), (90814, 2), (90815, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum396 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum397 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum398 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum396 (mem454 Elkies28.K28Z043.datum396 hm0) ⟨90813, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum397 (mem454 Elkies28.K28Z043.datum397 hm1) ⟨90814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum398 (mem454 Elkies28.K28Z043.datum398 hm2) ⟨90815, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148797

namespace Row148798
local instance : Fact (Nat.Prime 1173001) := ⟨Elkies28.K28Z043.datum402.prime⟩
noncomputable def split : SplitData 1173001 where
  t0 := Elkies28.K28Z043.datum402.translatedRoot
  t1 := Elkies28.K28Z043.datum403.translatedRoot
  t2 := Elkies28.K28Z043.datum404.translatedRoot
  exponent := Elkies28.K28Z043.datum402.exponent
  root0 := Elkies28.K28Z043.datum402.root
  root1 := Elkies28.K28Z043.datum403.root
  root2 := Elkies28.K28Z043.datum404.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90819, by decide⟩ ⟨90820, by decide⟩ ⟨90821, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148798) = [(90819, 2), (90820, 2), (90821, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum402 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum403 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum404 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum402 (mem454 Elkies28.K28Z043.datum402 hm0) ⟨90819, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum403 (mem454 Elkies28.K28Z043.datum403 hm1) ⟨90820, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum404 (mem454 Elkies28.K28Z043.datum404 hm2) ⟨90821, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148798

namespace Row148799
local instance : Fact (Nat.Prime 1173101) := ⟨Elkies28.K28Z043.datum407.prime⟩
noncomputable def split : SplitData 1173101 where
  t0 := Elkies28.K28Z043.datum407.translatedRoot
  t1 := Elkies28.K28Z043.datum408.translatedRoot
  t2 := Elkies28.K28Z043.datum409.translatedRoot
  exponent := Elkies28.K28Z043.datum407.exponent
  root0 := Elkies28.K28Z043.datum407.root
  root1 := Elkies28.K28Z043.datum408.root
  root2 := Elkies28.K28Z043.datum409.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90824, by decide⟩ ⟨90825, by decide⟩ ⟨90826, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148799) = [(90824, 2), (90825, 2), (90826, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum407 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum408 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum409 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum407 (mem454 Elkies28.K28Z043.datum407 hm0) ⟨90824, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum408 (mem454 Elkies28.K28Z043.datum408 hm1) ⟨90825, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum409 (mem454 Elkies28.K28Z043.datum409 hm2) ⟨90826, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148799

namespace Row148800
local instance : Fact (Nat.Prime 1173121) := ⟨Elkies28.K28Z043.datum410.prime⟩
noncomputable def split : SplitData 1173121 where
  t0 := Elkies28.K28Z043.datum410.translatedRoot
  t1 := Elkies28.K28Z043.datum411.translatedRoot
  t2 := Elkies28.K28Z043.datum412.translatedRoot
  exponent := Elkies28.K28Z043.datum410.exponent
  root0 := Elkies28.K28Z043.datum410.root
  root1 := Elkies28.K28Z043.datum411.root
  root2 := Elkies28.K28Z043.datum412.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90827, by decide⟩ ⟨90828, by decide⟩ ⟨90829, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148800) = [(90827, 2), (90828, 2), (90829, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum410 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum411 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum412 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum410 (mem454 Elkies28.K28Z043.datum410 hm0) ⟨90827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum411 (mem454 Elkies28.K28Z043.datum411 hm1) ⟨90828, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum412 (mem454 Elkies28.K28Z043.datum412 hm2) ⟨90829, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148800

namespace Row148801
local instance : Fact (Nat.Prime 1173259) := ⟨Elkies28.K28Z043.datum420.prime⟩
noncomputable def split : SplitData 1173259 where
  t0 := Elkies28.K28Z043.datum420.translatedRoot
  t1 := Elkies28.K28Z043.datum421.translatedRoot
  t2 := Elkies28.K28Z043.datum422.translatedRoot
  exponent := Elkies28.K28Z043.datum420.exponent
  root0 := Elkies28.K28Z043.datum420.root
  root1 := Elkies28.K28Z043.datum421.root
  root2 := Elkies28.K28Z043.datum422.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90837, by decide⟩ ⟨90838, by decide⟩ ⟨90839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148801) = [(90837, 2), (90838, 2), (90839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum420 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum421 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum422 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum420 (mem454 Elkies28.K28Z043.datum420 hm0) ⟨90837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum421 (mem454 Elkies28.K28Z043.datum421 hm1) ⟨90838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum422 (mem454 Elkies28.K28Z043.datum422 hm2) ⟨90839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148801

namespace Row148802
local instance : Fact (Nat.Prime 1173343) := ⟨Elkies28.K28Z043.datum424.prime⟩
noncomputable def split : SplitData 1173343 where
  t0 := Elkies28.K28Z043.datum424.translatedRoot
  t1 := Elkies28.K28Z043.datum425.translatedRoot
  t2 := Elkies28.K28Z043.datum426.translatedRoot
  exponent := Elkies28.K28Z043.datum424.exponent
  root0 := Elkies28.K28Z043.datum424.root
  root1 := Elkies28.K28Z043.datum425.root
  root2 := Elkies28.K28Z043.datum426.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90841, by decide⟩ ⟨90842, by decide⟩ ⟨90843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148802) = [(90841, 2), (90842, 2), (90843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum424 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum425 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum426 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum424 (mem454 Elkies28.K28Z043.datum424 hm0) ⟨90841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum425 (mem454 Elkies28.K28Z043.datum425 hm1) ⟨90842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum426 (mem454 Elkies28.K28Z043.datum426 hm2) ⟨90843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148802

namespace Row148803
local instance : Fact (Nat.Prime 1173407) := ⟨Elkies28.K28Z043.datum431.prime⟩
noncomputable def split : SplitData 1173407 where
  t0 := Elkies28.K28Z043.datum431.translatedRoot
  t1 := Elkies28.K28Z043.datum432.translatedRoot
  t2 := Elkies28.K28Z043.datum433.translatedRoot
  exponent := Elkies28.K28Z043.datum431.exponent
  root0 := Elkies28.K28Z043.datum431.root
  root1 := Elkies28.K28Z043.datum432.root
  root2 := Elkies28.K28Z043.datum433.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90848, by decide⟩ ⟨90849, by decide⟩ ⟨90850, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148803) = [(90848, 2), (90849, 2), (90850, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum431 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum432 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum433 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum431 (mem454 Elkies28.K28Z043.datum431 hm0) ⟨90848, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum432 (mem454 Elkies28.K28Z043.datum432 hm1) ⟨90849, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum433 (mem454 Elkies28.K28Z043.datum433 hm2) ⟨90850, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148803

namespace Row148804
local instance : Fact (Nat.Prime 1173433) := ⟨Elkies28.K28Z043.datum434.prime⟩
noncomputable def split : SplitData 1173433 where
  t0 := Elkies28.K28Z043.datum434.translatedRoot
  t1 := Elkies28.K28Z043.datum435.translatedRoot
  t2 := Elkies28.K28Z043.datum436.translatedRoot
  exponent := Elkies28.K28Z043.datum434.exponent
  root0 := Elkies28.K28Z043.datum434.root
  root1 := Elkies28.K28Z043.datum435.root
  root2 := Elkies28.K28Z043.datum436.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90851, by decide⟩ ⟨90852, by decide⟩ ⟨90853, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148804) = [(90851, 2), (90852, 2), (90853, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum434 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum435 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum436 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum434 (mem454 Elkies28.K28Z043.datum434 hm0) ⟨90851, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum435 (mem454 Elkies28.K28Z043.datum435 hm1) ⟨90852, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum436 (mem454 Elkies28.K28Z043.datum436 hm2) ⟨90853, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148804

namespace Row148805
local instance : Fact (Nat.Prime 1173539) := ⟨Elkies28.K28Z043.datum439.prime⟩
noncomputable def split : SplitData 1173539 where
  t0 := Elkies28.K28Z043.datum439.translatedRoot
  t1 := Elkies28.K28Z043.datum440.translatedRoot
  t2 := Elkies28.K28Z043.datum441.translatedRoot
  exponent := Elkies28.K28Z043.datum439.exponent
  root0 := Elkies28.K28Z043.datum439.root
  root1 := Elkies28.K28Z043.datum440.root
  root2 := Elkies28.K28Z043.datum441.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90856, by decide⟩ ⟨90857, by decide⟩ ⟨90858, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148805) = [(90856, 2), (90857, 2), (90858, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum439 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum440 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum441 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum439 (mem454 Elkies28.K28Z043.datum439 hm0) ⟨90856, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum440 (mem454 Elkies28.K28Z043.datum440 hm1) ⟨90857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum441 (mem454 Elkies28.K28Z043.datum441 hm2) ⟨90858, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148805

namespace Row148806
local instance : Fact (Nat.Prime 1173551) := ⟨Elkies28.K28Z043.datum443.prime⟩
noncomputable def split : SplitData 1173551 where
  t0 := Elkies28.K28Z043.datum443.translatedRoot
  t1 := Elkies28.K28Z043.datum444.translatedRoot
  t2 := Elkies28.K28Z043.datum445.translatedRoot
  exponent := Elkies28.K28Z043.datum443.exponent
  root0 := Elkies28.K28Z043.datum443.root
  root1 := Elkies28.K28Z043.datum444.root
  root2 := Elkies28.K28Z043.datum445.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90860, by decide⟩ ⟨90861, by decide⟩ ⟨90862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148806) = [(90860, 2), (90861, 2), (90862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum443 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum444 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum445 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum443 (mem454 Elkies28.K28Z043.datum443 hm0) ⟨90860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum444 (mem454 Elkies28.K28Z043.datum444 hm1) ⟨90861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum445 (mem454 Elkies28.K28Z043.datum445 hm2) ⟨90862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148806

namespace Row148807
local instance : Fact (Nat.Prime 1173587) := ⟨Elkies28.K28Z043.datum448.prime⟩
noncomputable def split : SplitData 1173587 where
  t0 := Elkies28.K28Z043.datum448.translatedRoot
  t1 := Elkies28.K28Z043.datum449.translatedRoot
  t2 := Elkies28.K28Z043.datum450.translatedRoot
  exponent := Elkies28.K28Z043.datum448.exponent
  root0 := Elkies28.K28Z043.datum448.root
  root1 := Elkies28.K28Z043.datum449.root
  root2 := Elkies28.K28Z043.datum450.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90865, by decide⟩ ⟨90866, by decide⟩ ⟨90867, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148807) = [(90865, 2), (90866, 2), (90867, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum448 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum449 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum450 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum448 (mem454 Elkies28.K28Z043.datum448 hm0) ⟨90865, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum449 (mem454 Elkies28.K28Z043.datum449 hm1) ⟨90866, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum450 (mem454 Elkies28.K28Z043.datum450 hm2) ⟨90867, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148807

namespace Row148808
local instance : Fact (Nat.Prime 1173589) := ⟨Elkies28.K28Z043.datum451.prime⟩
noncomputable def split : SplitData 1173589 where
  t0 := Elkies28.K28Z043.datum451.translatedRoot
  t1 := Elkies28.K28Z043.datum452.translatedRoot
  t2 := Elkies28.K28Z043.datum453.translatedRoot
  exponent := Elkies28.K28Z043.datum451.exponent
  root0 := Elkies28.K28Z043.datum451.root
  root1 := Elkies28.K28Z043.datum452.root
  root2 := Elkies28.K28Z043.datum453.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90868, by decide⟩ ⟨90869, by decide⟩ ⟨90870, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148808) = [(90868, 2), (90869, 2), (90870, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum451 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum452 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum453 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum451 (mem454 Elkies28.K28Z043.datum451 hm0) ⟨90868, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum452 (mem454 Elkies28.K28Z043.datum452 hm1) ⟨90869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum453 (mem454 Elkies28.K28Z043.datum453 hm2) ⟨90870, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148808

namespace Row148809
local instance : Fact (Nat.Prime 1173617) := ⟨Elkies28.K28Z043.datum455.prime⟩
noncomputable def split : SplitData 1173617 where
  t0 := Elkies28.K28Z043.datum455.translatedRoot
  t1 := Elkies28.K28Z043.datum456.translatedRoot
  t2 := Elkies28.K28Z043.datum457.translatedRoot
  exponent := Elkies28.K28Z043.datum455.exponent
  root0 := Elkies28.K28Z043.datum455.root
  root1 := Elkies28.K28Z043.datum456.root
  root2 := Elkies28.K28Z043.datum457.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90872, by decide⟩ ⟨90873, by decide⟩ ⟨90874, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148809) = [(90872, 2), (90873, 2), (90874, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum455 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum456 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum457 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum455 (mem454 Elkies28.K28Z043.datum455 hm0) ⟨90872, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum456 (mem454 Elkies28.K28Z043.datum456 hm1) ⟨90873, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum457 (mem454 Elkies28.K28Z043.datum457 hm2) ⟨90874, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148809

namespace Row148810
local instance : Fact (Nat.Prime 1173749) := ⟨Elkies28.K28Z043.datum459.prime⟩
noncomputable def split : SplitData 1173749 where
  t0 := Elkies28.K28Z043.datum459.translatedRoot
  t1 := Elkies28.K28Z043.datum460.translatedRoot
  t2 := Elkies28.K28Z043.datum461.translatedRoot
  exponent := Elkies28.K28Z043.datum459.exponent
  root0 := Elkies28.K28Z043.datum459.root
  root1 := Elkies28.K28Z043.datum460.root
  root2 := Elkies28.K28Z043.datum461.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90876, by decide⟩ ⟨90877, by decide⟩ ⟨90878, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148810) = [(90876, 2), (90877, 2), (90878, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum459 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum460 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum461 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum459 (mem454 Elkies28.K28Z043.datum459 hm0) ⟨90876, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum460 (mem454 Elkies28.K28Z043.datum460 hm1) ⟨90877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum461 (mem454 Elkies28.K28Z043.datum461 hm2) ⟨90878, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148810

namespace Row148811
local instance : Fact (Nat.Prime 1173787) := ⟨Elkies28.K28Z043.datum462.prime⟩
noncomputable def split : SplitData 1173787 where
  t0 := Elkies28.K28Z043.datum462.translatedRoot
  t1 := Elkies28.K28Z043.datum463.translatedRoot
  t2 := Elkies28.K28Z043.datum464.translatedRoot
  exponent := Elkies28.K28Z043.datum462.exponent
  root0 := Elkies28.K28Z043.datum462.root
  root1 := Elkies28.K28Z043.datum463.root
  root2 := Elkies28.K28Z043.datum464.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90879, by decide⟩ ⟨90880, by decide⟩ ⟨90881, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148811) = [(90879, 2), (90880, 2), (90881, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum462 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum463 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum464 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum462 (mem454 Elkies28.K28Z043.datum462 hm0) ⟨90879, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum463 (mem454 Elkies28.K28Z043.datum463 hm1) ⟨90880, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum464 (mem454 Elkies28.K28Z043.datum464 hm2) ⟨90881, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148811

namespace Row148812
local instance : Fact (Nat.Prime 1173841) := ⟨Elkies28.K28Z043.datum468.prime⟩
noncomputable def split : SplitData 1173841 where
  t0 := Elkies28.K28Z043.datum468.translatedRoot
  t1 := Elkies28.K28Z043.datum469.translatedRoot
  t2 := Elkies28.K28Z043.datum470.translatedRoot
  exponent := Elkies28.K28Z043.datum468.exponent
  root0 := Elkies28.K28Z043.datum468.root
  root1 := Elkies28.K28Z043.datum469.root
  root2 := Elkies28.K28Z043.datum470.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90885, by decide⟩ ⟨90886, by decide⟩ ⟨90887, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148812) = [(90885, 2), (90886, 2), (90887, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum468 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum469 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum470 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum468 (mem454 Elkies28.K28Z043.datum468 hm0) ⟨90885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum469 (mem454 Elkies28.K28Z043.datum469 hm1) ⟨90886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum470 (mem454 Elkies28.K28Z043.datum470 hm2) ⟨90887, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148812

namespace Row148813
local instance : Fact (Nat.Prime 1173881) := ⟨Elkies28.K28Z043.datum472.prime⟩
noncomputable def split : SplitData 1173881 where
  t0 := Elkies28.K28Z043.datum472.translatedRoot
  t1 := Elkies28.K28Z043.datum473.translatedRoot
  t2 := Elkies28.K28Z043.datum474.translatedRoot
  exponent := Elkies28.K28Z043.datum472.exponent
  root0 := Elkies28.K28Z043.datum472.root
  root1 := Elkies28.K28Z043.datum473.root
  root2 := Elkies28.K28Z043.datum474.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90889, by decide⟩ ⟨90890, by decide⟩ ⟨90891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148813) = [(90889, 2), (90890, 2), (90891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum472 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum473 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum474 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum472 (mem454 Elkies28.K28Z043.datum472 hm0) ⟨90889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum473 (mem454 Elkies28.K28Z043.datum473 hm1) ⟨90890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum474 (mem454 Elkies28.K28Z043.datum474 hm2) ⟨90891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148813

namespace Row148814
local instance : Fact (Nat.Prime 1174031) := ⟨Elkies28.K28Z043.datum482.prime⟩
noncomputable def split : SplitData 1174031 where
  t0 := Elkies28.K28Z043.datum482.translatedRoot
  t1 := Elkies28.K28Z043.datum483.translatedRoot
  t2 := Elkies28.K28Z043.datum484.translatedRoot
  exponent := Elkies28.K28Z043.datum482.exponent
  root0 := Elkies28.K28Z043.datum482.root
  root1 := Elkies28.K28Z043.datum483.root
  root2 := Elkies28.K28Z043.datum484.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90899, by decide⟩ ⟨90900, by decide⟩ ⟨90901, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148814) = [(90899, 2), (90900, 2), (90901, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum482 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum483 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum484 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum482 (mem454 Elkies28.K28Z043.datum482 hm0) ⟨90899, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum483 (mem454 Elkies28.K28Z043.datum483 hm1) ⟨90900, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum484 (mem454 Elkies28.K28Z043.datum484 hm2) ⟨90901, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148814

namespace Row148815
local instance : Fact (Nat.Prime 1174079) := ⟨Elkies28.K28Z043.datum487.prime⟩
noncomputable def split : SplitData 1174079 where
  t0 := Elkies28.K28Z043.datum487.translatedRoot
  t1 := Elkies28.K28Z043.datum488.translatedRoot
  t2 := Elkies28.K28Z043.datum489.translatedRoot
  exponent := Elkies28.K28Z043.datum487.exponent
  root0 := Elkies28.K28Z043.datum487.root
  root1 := Elkies28.K28Z043.datum488.root
  root2 := Elkies28.K28Z043.datum489.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90904, by decide⟩ ⟨90905, by decide⟩ ⟨90906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148815) = [(90904, 2), (90905, 2), (90906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum487 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum488 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum489 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum487 (mem454 Elkies28.K28Z043.datum487 hm0) ⟨90904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum488 (mem454 Elkies28.K28Z043.datum488 hm1) ⟨90905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum489 (mem454 Elkies28.K28Z043.datum489 hm2) ⟨90906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148815

namespace Row148816
local instance : Fact (Nat.Prime 1174093) := ⟨Elkies28.K28Z043.datum490.prime⟩
noncomputable def split : SplitData 1174093 where
  t0 := Elkies28.K28Z043.datum490.translatedRoot
  t1 := Elkies28.K28Z043.datum491.translatedRoot
  t2 := Elkies28.K28Z043.datum492.translatedRoot
  exponent := Elkies28.K28Z043.datum490.exponent
  root0 := Elkies28.K28Z043.datum490.root
  root1 := Elkies28.K28Z043.datum491.root
  root2 := Elkies28.K28Z043.datum492.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90907, by decide⟩ ⟨90908, by decide⟩ ⟨90909, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148816) = [(90907, 2), (90908, 2), (90909, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum490 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum491 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum492 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum490 (mem454 Elkies28.K28Z043.datum490 hm0) ⟨90907, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum491 (mem454 Elkies28.K28Z043.datum491 hm1) ⟨90908, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum492 (mem454 Elkies28.K28Z043.datum492 hm2) ⟨90909, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148816

namespace Row148817
local instance : Fact (Nat.Prime 1174163) := ⟨Elkies28.K28Z043.datum495.prime⟩
noncomputable def split : SplitData 1174163 where
  t0 := Elkies28.K28Z043.datum495.translatedRoot
  t1 := Elkies28.K28Z043.datum496.translatedRoot
  t2 := Elkies28.K28Z043.datum497.translatedRoot
  exponent := Elkies28.K28Z043.datum495.exponent
  root0 := Elkies28.K28Z043.datum495.root
  root1 := Elkies28.K28Z043.datum496.root
  root2 := Elkies28.K28Z043.datum497.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90912, by decide⟩ ⟨90913, by decide⟩ ⟨90914, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148817) = [(90912, 2), (90913, 2), (90914, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum495 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum496 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum497 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum495 (mem454 Elkies28.K28Z043.datum495 hm0) ⟨90912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum496 (mem454 Elkies28.K28Z043.datum496 hm1) ⟨90913, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum497 (mem454 Elkies28.K28Z043.datum497 hm2) ⟨90914, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148817

namespace Row148818
local instance : Fact (Nat.Prime 1174301) := ⟨Elkies28.K28Z043.datum504.prime⟩
noncomputable def split : SplitData 1174301 where
  t0 := Elkies28.K28Z043.datum504.translatedRoot
  t1 := Elkies28.K28Z043.datum505.translatedRoot
  t2 := Elkies28.K28Z043.datum506.translatedRoot
  exponent := Elkies28.K28Z043.datum504.exponent
  root0 := Elkies28.K28Z043.datum504.root
  root1 := Elkies28.K28Z043.datum505.root
  root2 := Elkies28.K28Z043.datum506.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90921, by decide⟩ ⟨90922, by decide⟩ ⟨90923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148818) = [(90921, 2), (90922, 2), (90923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum504 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum505 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum506 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum504 (mem454 Elkies28.K28Z043.datum504 hm0) ⟨90921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum505 (mem454 Elkies28.K28Z043.datum505 hm1) ⟨90922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum506 (mem454 Elkies28.K28Z043.datum506 hm2) ⟨90923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148818

namespace Row148819
local instance : Fact (Nat.Prime 1174331) := ⟨Elkies28.K28Z043.datum508.prime⟩
noncomputable def split : SplitData 1174331 where
  t0 := Elkies28.K28Z043.datum508.translatedRoot
  t1 := Elkies28.K28Z043.datum509.translatedRoot
  t2 := Elkies28.K28Z043.datum510.translatedRoot
  exponent := Elkies28.K28Z043.datum508.exponent
  root0 := Elkies28.K28Z043.datum508.root
  root1 := Elkies28.K28Z043.datum509.root
  root2 := Elkies28.K28Z043.datum510.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90925, by decide⟩ ⟨90926, by decide⟩ ⟨90927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148819) = [(90925, 2), (90926, 2), (90927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum508 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum509 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum510 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum508 (mem454 Elkies28.K28Z043.datum508 hm0) ⟨90925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum509 (mem454 Elkies28.K28Z043.datum509 hm1) ⟨90926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum510 (mem454 Elkies28.K28Z043.datum510 hm2) ⟨90927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148819

namespace Row148820
local instance : Fact (Nat.Prime 1174361) := ⟨Elkies28.K28Z043.datum513.prime⟩
noncomputable def split : SplitData 1174361 where
  t0 := Elkies28.K28Z043.datum513.translatedRoot
  t1 := Elkies28.K28Z043.datum514.translatedRoot
  t2 := Elkies28.K28Z043.datum515.translatedRoot
  exponent := Elkies28.K28Z043.datum513.exponent
  root0 := Elkies28.K28Z043.datum513.root
  root1 := Elkies28.K28Z043.datum514.root
  root2 := Elkies28.K28Z043.datum515.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90930, by decide⟩ ⟨90931, by decide⟩ ⟨90932, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148820) = [(90930, 2), (90931, 2), (90932, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum513 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum514 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum515 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum513 (mem454 Elkies28.K28Z043.datum513 hm0) ⟨90930, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum514 (mem454 Elkies28.K28Z043.datum514 hm1) ⟨90931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum515 (mem454 Elkies28.K28Z043.datum515 hm2) ⟨90932, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148820

namespace Row148821
local instance : Fact (Nat.Prime 1174469) := ⟨Elkies28.K28Z043.datum519.prime⟩
noncomputable def split : SplitData 1174469 where
  t0 := Elkies28.K28Z043.datum519.translatedRoot
  t1 := Elkies28.K28Z043.datum520.translatedRoot
  t2 := Elkies28.K28Z043.datum521.translatedRoot
  exponent := Elkies28.K28Z043.datum519.exponent
  root0 := Elkies28.K28Z043.datum519.root
  root1 := Elkies28.K28Z043.datum520.root
  root2 := Elkies28.K28Z043.datum521.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90936, by decide⟩ ⟨90937, by decide⟩ ⟨90938, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148821) = [(90936, 2), (90937, 2), (90938, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum519 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum520 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum521 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum519 (mem454 Elkies28.K28Z043.datum519 hm0) ⟨90936, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum520 (mem454 Elkies28.K28Z043.datum520 hm1) ⟨90937, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum521 (mem454 Elkies28.K28Z043.datum521 hm2) ⟨90938, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148821

namespace Row148822
local instance : Fact (Nat.Prime 1174477) := ⟨Elkies28.K28Z043.datum522.prime⟩
noncomputable def split : SplitData 1174477 where
  t0 := Elkies28.K28Z043.datum522.translatedRoot
  t1 := Elkies28.K28Z043.datum523.translatedRoot
  t2 := Elkies28.K28Z043.datum524.translatedRoot
  exponent := Elkies28.K28Z043.datum522.exponent
  root0 := Elkies28.K28Z043.datum522.root
  root1 := Elkies28.K28Z043.datum523.root
  root2 := Elkies28.K28Z043.datum524.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90939, by decide⟩ ⟨90940, by decide⟩ ⟨90941, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148822) = [(90939, 2), (90940, 2), (90941, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum522 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum523 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum524 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum522 (mem454 Elkies28.K28Z043.datum522 hm0) ⟨90939, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum523 (mem454 Elkies28.K28Z043.datum523 hm1) ⟨90940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum524 (mem454 Elkies28.K28Z043.datum524 hm2) ⟨90941, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148822

namespace Row148823
local instance : Fact (Nat.Prime 1174487) := ⟨Elkies28.K28Z043.datum525.prime⟩
noncomputable def split : SplitData 1174487 where
  t0 := Elkies28.K28Z043.datum525.translatedRoot
  t1 := Elkies28.K28Z043.datum526.translatedRoot
  t2 := Elkies28.K28Z043.datum527.translatedRoot
  exponent := Elkies28.K28Z043.datum525.exponent
  root0 := Elkies28.K28Z043.datum525.root
  root1 := Elkies28.K28Z043.datum526.root
  root2 := Elkies28.K28Z043.datum527.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90942, by decide⟩ ⟨90943, by decide⟩ ⟨90944, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148823) = [(90942, 2), (90943, 2), (90944, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum525 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum526 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum527 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum525 (mem454 Elkies28.K28Z043.datum525 hm0) ⟨90942, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum526 (mem454 Elkies28.K28Z043.datum526 hm1) ⟨90943, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum527 (mem454 Elkies28.K28Z043.datum527 hm2) ⟨90944, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148823

namespace Row148824
local instance : Fact (Nat.Prime 1174507) := ⟨Elkies28.K28Z043.datum528.prime⟩
noncomputable def split : SplitData 1174507 where
  t0 := Elkies28.K28Z043.datum528.translatedRoot
  t1 := Elkies28.K28Z043.datum529.translatedRoot
  t2 := Elkies28.K28Z043.datum530.translatedRoot
  exponent := Elkies28.K28Z043.datum528.exponent
  root0 := Elkies28.K28Z043.datum528.root
  root1 := Elkies28.K28Z043.datum529.root
  root2 := Elkies28.K28Z043.datum530.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90945, by decide⟩ ⟨90946, by decide⟩ ⟨90947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148824) = [(90945, 2), (90946, 2), (90947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum528 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum529 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum530 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum528 (mem454 Elkies28.K28Z043.datum528 hm0) ⟨90945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum529 (mem454 Elkies28.K28Z043.datum529 hm1) ⟨90946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum530 (mem454 Elkies28.K28Z043.datum530 hm2) ⟨90947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148824

namespace Row148825
local instance : Fact (Nat.Prime 1174601) := ⟨Elkies28.K28Z043.datum533.prime⟩
noncomputable def split : SplitData 1174601 where
  t0 := Elkies28.K28Z043.datum533.translatedRoot
  t1 := Elkies28.K28Z043.datum534.translatedRoot
  t2 := Elkies28.K28Z043.datum535.translatedRoot
  exponent := Elkies28.K28Z043.datum533.exponent
  root0 := Elkies28.K28Z043.datum533.root
  root1 := Elkies28.K28Z043.datum534.root
  root2 := Elkies28.K28Z043.datum535.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90950, by decide⟩ ⟨90951, by decide⟩ ⟨90952, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148825) = [(90950, 2), (90951, 2), (90952, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum533 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum534 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum535 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum533 (mem454 Elkies28.K28Z043.datum533 hm0) ⟨90950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum534 (mem454 Elkies28.K28Z043.datum534 hm1) ⟨90951, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum535 (mem454 Elkies28.K28Z043.datum535 hm2) ⟨90952, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148825

namespace Row148826
local instance : Fact (Nat.Prime 1174687) := ⟨Elkies28.K28Z043.datum539.prime⟩
noncomputable def split : SplitData 1174687 where
  t0 := Elkies28.K28Z043.datum539.translatedRoot
  t1 := Elkies28.K28Z043.datum540.translatedRoot
  t2 := Elkies28.K28Z043.datum541.translatedRoot
  exponent := Elkies28.K28Z043.datum539.exponent
  root0 := Elkies28.K28Z043.datum539.root
  root1 := Elkies28.K28Z043.datum540.root
  root2 := Elkies28.K28Z043.datum541.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90956, by decide⟩ ⟨90957, by decide⟩ ⟨90958, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148826) = [(90956, 2), (90957, 2), (90958, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum539 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum540 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum541 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum539 (mem454 Elkies28.K28Z043.datum539 hm0) ⟨90956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum540 (mem454 Elkies28.K28Z043.datum540 hm1) ⟨90957, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum541 (mem454 Elkies28.K28Z043.datum541 hm2) ⟨90958, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148826

namespace Row148827
local instance : Fact (Nat.Prime 1174727) := ⟨Elkies28.K28Z043.datum544.prime⟩
noncomputable def split : SplitData 1174727 where
  t0 := Elkies28.K28Z043.datum544.translatedRoot
  t1 := Elkies28.K28Z043.datum545.translatedRoot
  t2 := Elkies28.K28Z043.datum546.translatedRoot
  exponent := Elkies28.K28Z043.datum544.exponent
  root0 := Elkies28.K28Z043.datum544.root
  root1 := Elkies28.K28Z043.datum545.root
  root2 := Elkies28.K28Z043.datum546.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90961, by decide⟩ ⟨90962, by decide⟩ ⟨90963, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148827) = [(90961, 2), (90962, 2), (90963, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum544 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum545 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum546 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum544 (mem454 Elkies28.K28Z043.datum544 hm0) ⟨90961, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum545 (mem454 Elkies28.K28Z043.datum545 hm1) ⟨90962, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum546 (mem454 Elkies28.K28Z043.datum546 hm2) ⟨90963, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148827

namespace Row148828
local instance : Fact (Nat.Prime 1174763) := ⟨Elkies28.K28Z043.datum548.prime⟩
noncomputable def split : SplitData 1174763 where
  t0 := Elkies28.K28Z043.datum548.translatedRoot
  t1 := Elkies28.K28Z043.datum549.translatedRoot
  t2 := Elkies28.K28Z043.datum550.translatedRoot
  exponent := Elkies28.K28Z043.datum548.exponent
  root0 := Elkies28.K28Z043.datum548.root
  root1 := Elkies28.K28Z043.datum549.root
  root2 := Elkies28.K28Z043.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90965, by decide⟩ ⟨90966, by decide⟩ ⟨90967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148828) = [(90965, 2), (90966, 2), (90967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum548 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum549 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum550 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum548 (mem454 Elkies28.K28Z043.datum548 hm0) ⟨90965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum549 (mem454 Elkies28.K28Z043.datum549 hm1) ⟨90966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum550 (mem454 Elkies28.K28Z043.datum550 hm2) ⟨90967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148828

namespace Row148829
local instance : Fact (Nat.Prime 1174847) := ⟨Elkies28.K28Z043.datum556.prime⟩
noncomputable def split : SplitData 1174847 where
  t0 := Elkies28.K28Z043.datum556.translatedRoot
  t1 := Elkies28.K28Z043.datum557.translatedRoot
  t2 := Elkies28.K28Z043.datum558.translatedRoot
  exponent := Elkies28.K28Z043.datum556.exponent
  root0 := Elkies28.K28Z043.datum556.root
  root1 := Elkies28.K28Z043.datum557.root
  root2 := Elkies28.K28Z043.datum558.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90973, by decide⟩ ⟨90974, by decide⟩ ⟨90975, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148829) = [(90973, 2), (90974, 2), (90975, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum556 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum557 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum558 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum556 (mem454 Elkies28.K28Z043.datum556 hm0) ⟨90973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum557 (mem454 Elkies28.K28Z043.datum557 hm1) ⟨90974, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum558 (mem454 Elkies28.K28Z043.datum558 hm2) ⟨90975, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148829

namespace Row148830
local instance : Fact (Nat.Prime 1174919) := ⟨Elkies28.K28Z043.datum562.prime⟩
noncomputable def split : SplitData 1174919 where
  t0 := Elkies28.K28Z043.datum562.translatedRoot
  t1 := Elkies28.K28Z043.datum563.translatedRoot
  t2 := Elkies28.K28Z043.datum564.translatedRoot
  exponent := Elkies28.K28Z043.datum562.exponent
  root0 := Elkies28.K28Z043.datum562.root
  root1 := Elkies28.K28Z043.datum563.root
  root2 := Elkies28.K28Z043.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90979, by decide⟩ ⟨90980, by decide⟩ ⟨90981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148830) = [(90979, 2), (90980, 2), (90981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum562 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum563 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum564 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum562 (mem454 Elkies28.K28Z043.datum562 hm0) ⟨90979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum563 (mem454 Elkies28.K28Z043.datum563 hm1) ⟨90980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum564 (mem454 Elkies28.K28Z043.datum564 hm2) ⟨90981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148830

namespace Row148831
local instance : Fact (Nat.Prime 1174949) := ⟨Elkies28.K28Z043.datum565.prime⟩
noncomputable def split : SplitData 1174949 where
  t0 := Elkies28.K28Z043.datum565.translatedRoot
  t1 := Elkies28.K28Z043.datum566.translatedRoot
  t2 := Elkies28.K28Z043.datum567.translatedRoot
  exponent := Elkies28.K28Z043.datum565.exponent
  root0 := Elkies28.K28Z043.datum565.root
  root1 := Elkies28.K28Z043.datum566.root
  root2 := Elkies28.K28Z043.datum567.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90982, by decide⟩ ⟨90983, by decide⟩ ⟨90984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148831) = [(90982, 2), (90983, 2), (90984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum565 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum566 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum567 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum565 (mem454 Elkies28.K28Z043.datum565 hm0) ⟨90982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum566 (mem454 Elkies28.K28Z043.datum566 hm1) ⟨90983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum567 (mem454 Elkies28.K28Z043.datum567 hm2) ⟨90984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148831

namespace Row148832
local instance : Fact (Nat.Prime 1175003) := ⟨Elkies28.K28Z043.datum570.prime⟩
noncomputable def split : SplitData 1175003 where
  t0 := Elkies28.K28Z043.datum570.translatedRoot
  t1 := Elkies28.K28Z043.datum571.translatedRoot
  t2 := Elkies28.K28Z043.datum572.translatedRoot
  exponent := Elkies28.K28Z043.datum570.exponent
  root0 := Elkies28.K28Z043.datum570.root
  root1 := Elkies28.K28Z043.datum571.root
  root2 := Elkies28.K28Z043.datum572.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90987, by decide⟩ ⟨90988, by decide⟩ ⟨90989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148832) = [(90987, 2), (90988, 2), (90989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum570 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum571 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum572 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum570 (mem454 Elkies28.K28Z043.datum570 hm0) ⟨90987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum571 (mem454 Elkies28.K28Z043.datum571 hm1) ⟨90988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum572 (mem454 Elkies28.K28Z043.datum572 hm2) ⟨90989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148832

namespace Row148833
local instance : Fact (Nat.Prime 1175173) := ⟨Elkies28.K28Z043.datum575.prime⟩
noncomputable def split : SplitData 1175173 where
  t0 := Elkies28.K28Z043.datum575.translatedRoot
  t1 := Elkies28.K28Z043.datum576.translatedRoot
  t2 := Elkies28.K28Z043.datum577.translatedRoot
  exponent := Elkies28.K28Z043.datum575.exponent
  root0 := Elkies28.K28Z043.datum575.root
  root1 := Elkies28.K28Z043.datum576.root
  root2 := Elkies28.K28Z043.datum577.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90992, by decide⟩ ⟨90993, by decide⟩ ⟨90994, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148833) = [(90992, 2), (90993, 2), (90994, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum575 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum576 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum577 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum575 (mem454 Elkies28.K28Z043.datum575 hm0) ⟨90992, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum576 (mem454 Elkies28.K28Z043.datum576 hm1) ⟨90993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum577 (mem454 Elkies28.K28Z043.datum577 hm2) ⟨90994, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148833

namespace Row148834
local instance : Fact (Nat.Prime 1175243) := ⟨Elkies28.K28Z043.datum579.prime⟩
noncomputable def split : SplitData 1175243 where
  t0 := Elkies28.K28Z043.datum579.translatedRoot
  t1 := Elkies28.K28Z043.datum580.translatedRoot
  t2 := Elkies28.K28Z043.datum581.translatedRoot
  exponent := Elkies28.K28Z043.datum579.exponent
  root0 := Elkies28.K28Z043.datum579.root
  root1 := Elkies28.K28Z043.datum580.root
  root2 := Elkies28.K28Z043.datum581.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨90996, by decide⟩ ⟨90997, by decide⟩ ⟨90998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148834) = [(90996, 2), (90997, 2), (90998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum579 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum580 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum581 ∈ Elkies28.K28C454.rawData := by simp [Elkies28.K28C454.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum579 (mem454 Elkies28.K28Z043.datum579 hm0) ⟨90996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum580 (mem454 Elkies28.K28Z043.datum580 hm1) ⟨90997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum581 (mem454 Elkies28.K28Z043.datum581 hm2) ⟨90998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148834

namespace Row148835
local instance : Fact (Nat.Prime 1175591) := ⟨Elkies28.K28Z043.datum594.prime⟩
noncomputable def split : SplitData 1175591 where
  t0 := Elkies28.K28Z043.datum594.translatedRoot
  t1 := Elkies28.K28Z043.datum595.translatedRoot
  t2 := Elkies28.K28Z043.datum596.translatedRoot
  exponent := Elkies28.K28Z043.datum594.exponent
  root0 := Elkies28.K28Z043.datum594.root
  root1 := Elkies28.K28Z043.datum595.root
  root2 := Elkies28.K28Z043.datum596.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91011, by decide⟩ ⟨91012, by decide⟩ ⟨91013, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148835) = [(91011, 2), (91012, 2), (91013, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum594 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum595 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum596 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum594 (mem455 Elkies28.K28Z043.datum594 hm0) ⟨91011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum595 (mem455 Elkies28.K28Z043.datum595 hm1) ⟨91012, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum596 (mem455 Elkies28.K28Z043.datum596 hm2) ⟨91013, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148835

namespace Row148836
local instance : Fact (Nat.Prime 1175617) := ⟨Elkies28.K28Z043.datum597.prime⟩
noncomputable def split : SplitData 1175617 where
  t0 := Elkies28.K28Z043.datum597.translatedRoot
  t1 := Elkies28.K28Z043.datum598.translatedRoot
  t2 := Elkies28.K28Z043.datum599.translatedRoot
  exponent := Elkies28.K28Z043.datum597.exponent
  root0 := Elkies28.K28Z043.datum597.root
  root1 := Elkies28.K28Z043.datum598.root
  root2 := Elkies28.K28Z043.datum599.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91014, by decide⟩ ⟨91015, by decide⟩ ⟨91016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148836) = [(91014, 2), (91015, 2), (91016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum597 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum598 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum599 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum597 (mem455 Elkies28.K28Z043.datum597 hm0) ⟨91014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum598 (mem455 Elkies28.K28Z043.datum598 hm1) ⟨91015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum599 (mem455 Elkies28.K28Z043.datum599 hm2) ⟨91016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148836

namespace Row148837
local instance : Fact (Nat.Prime 1175791) := ⟨Elkies28.K28Z043.datum608.prime⟩
noncomputable def split : SplitData 1175791 where
  t0 := Elkies28.K28Z043.datum608.translatedRoot
  t1 := Elkies28.K28Z043.datum609.translatedRoot
  t2 := Elkies28.K28Z043.datum610.translatedRoot
  exponent := Elkies28.K28Z043.datum608.exponent
  root0 := Elkies28.K28Z043.datum608.root
  root1 := Elkies28.K28Z043.datum609.root
  root2 := Elkies28.K28Z043.datum610.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91025, by decide⟩ ⟨91026, by decide⟩ ⟨91027, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148837) = [(91025, 2), (91026, 2), (91027, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum608 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum609 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum610 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum608 (mem455 Elkies28.K28Z043.datum608 hm0) ⟨91025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum609 (mem455 Elkies28.K28Z043.datum609 hm1) ⟨91026, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum610 (mem455 Elkies28.K28Z043.datum610 hm2) ⟨91027, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148837

namespace Row148838
local instance : Fact (Nat.Prime 1175963) := ⟨Elkies28.K28Z043.datum622.prime⟩
noncomputable def split : SplitData 1175963 where
  t0 := Elkies28.K28Z043.datum622.translatedRoot
  t1 := Elkies28.K28Z043.datum623.translatedRoot
  t2 := Elkies28.K28Z043.datum624.translatedRoot
  exponent := Elkies28.K28Z043.datum622.exponent
  root0 := Elkies28.K28Z043.datum622.root
  root1 := Elkies28.K28Z043.datum623.root
  root2 := Elkies28.K28Z043.datum624.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91039, by decide⟩ ⟨91040, by decide⟩ ⟨91041, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148838) = [(91039, 2), (91040, 2), (91041, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum622 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum623 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum624 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum622 (mem455 Elkies28.K28Z043.datum622 hm0) ⟨91039, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum623 (mem455 Elkies28.K28Z043.datum623 hm1) ⟨91040, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum624 (mem455 Elkies28.K28Z043.datum624 hm2) ⟨91041, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148838

namespace Row148839
local instance : Fact (Nat.Prime 1176137) := ⟨Elkies28.K28Z043.datum632.prime⟩
noncomputable def split : SplitData 1176137 where
  t0 := Elkies28.K28Z043.datum632.translatedRoot
  t1 := Elkies28.K28Z043.datum633.translatedRoot
  t2 := Elkies28.K28Z043.datum634.translatedRoot
  exponent := Elkies28.K28Z043.datum632.exponent
  root0 := Elkies28.K28Z043.datum632.root
  root1 := Elkies28.K28Z043.datum633.root
  root2 := Elkies28.K28Z043.datum634.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91049, by decide⟩ ⟨91050, by decide⟩ ⟨91051, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148839) = [(91049, 2), (91050, 2), (91051, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum632 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum633 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum634 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum632 (mem455 Elkies28.K28Z043.datum632 hm0) ⟨91049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum633 (mem455 Elkies28.K28Z043.datum633 hm1) ⟨91050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum634 (mem455 Elkies28.K28Z043.datum634 hm2) ⟨91051, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148839

namespace Row148840
local instance : Fact (Nat.Prime 1176163) := ⟨Elkies28.K28Z043.datum635.prime⟩
noncomputable def split : SplitData 1176163 where
  t0 := Elkies28.K28Z043.datum635.translatedRoot
  t1 := Elkies28.K28Z043.datum636.translatedRoot
  t2 := Elkies28.K28Z043.datum637.translatedRoot
  exponent := Elkies28.K28Z043.datum635.exponent
  root0 := Elkies28.K28Z043.datum635.root
  root1 := Elkies28.K28Z043.datum636.root
  root2 := Elkies28.K28Z043.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91052, by decide⟩ ⟨91053, by decide⟩ ⟨91054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148840) = [(91052, 2), (91053, 2), (91054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum635 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum636 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum637 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum635 (mem455 Elkies28.K28Z043.datum635 hm0) ⟨91052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum636 (mem455 Elkies28.K28Z043.datum636 hm1) ⟨91053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum637 (mem455 Elkies28.K28Z043.datum637 hm2) ⟨91054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148840

namespace Row148841
local instance : Fact (Nat.Prime 1176353) := ⟨Elkies28.K28Z043.datum645.prime⟩
noncomputable def split : SplitData 1176353 where
  t0 := Elkies28.K28Z043.datum645.translatedRoot
  t1 := Elkies28.K28Z043.datum646.translatedRoot
  t2 := Elkies28.K28Z043.datum647.translatedRoot
  exponent := Elkies28.K28Z043.datum645.exponent
  root0 := Elkies28.K28Z043.datum645.root
  root1 := Elkies28.K28Z043.datum646.root
  root2 := Elkies28.K28Z043.datum647.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91062, by decide⟩ ⟨91063, by decide⟩ ⟨91064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148841) = [(91062, 2), (91063, 2), (91064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum645 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum646 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum647 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum645 (mem455 Elkies28.K28Z043.datum645 hm0) ⟨91062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum646 (mem455 Elkies28.K28Z043.datum646 hm1) ⟨91063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum647 (mem455 Elkies28.K28Z043.datum647 hm2) ⟨91064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148841

namespace Row148842
local instance : Fact (Nat.Prime 1176367) := ⟨Elkies28.K28Z043.datum648.prime⟩
noncomputable def split : SplitData 1176367 where
  t0 := Elkies28.K28Z043.datum648.translatedRoot
  t1 := Elkies28.K28Z043.datum649.translatedRoot
  t2 := Elkies28.K28Z043.datum650.translatedRoot
  exponent := Elkies28.K28Z043.datum648.exponent
  root0 := Elkies28.K28Z043.datum648.root
  root1 := Elkies28.K28Z043.datum649.root
  root2 := Elkies28.K28Z043.datum650.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91065, by decide⟩ ⟨91066, by decide⟩ ⟨91067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148842) = [(91065, 2), (91066, 2), (91067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum648 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum649 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum650 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum648 (mem455 Elkies28.K28Z043.datum648 hm0) ⟨91065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum649 (mem455 Elkies28.K28Z043.datum649 hm1) ⟨91066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum650 (mem455 Elkies28.K28Z043.datum650 hm2) ⟨91067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148842

namespace Row148843
local instance : Fact (Nat.Prime 1176463) := ⟨Elkies28.K28Z043.datum653.prime⟩
noncomputable def split : SplitData 1176463 where
  t0 := Elkies28.K28Z043.datum653.translatedRoot
  t1 := Elkies28.K28Z043.datum654.translatedRoot
  t2 := Elkies28.K28Z043.datum655.translatedRoot
  exponent := Elkies28.K28Z043.datum653.exponent
  root0 := Elkies28.K28Z043.datum653.root
  root1 := Elkies28.K28Z043.datum654.root
  root2 := Elkies28.K28Z043.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91070, by decide⟩ ⟨91071, by decide⟩ ⟨91072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148843) = [(91070, 2), (91071, 2), (91072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum653 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum654 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum655 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum653 (mem455 Elkies28.K28Z043.datum653 hm0) ⟨91070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum654 (mem455 Elkies28.K28Z043.datum654 hm1) ⟨91071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum655 (mem455 Elkies28.K28Z043.datum655 hm2) ⟨91072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148843

namespace Row148844
local instance : Fact (Nat.Prime 1176557) := ⟨Elkies28.K28Z043.datum658.prime⟩
noncomputable def split : SplitData 1176557 where
  t0 := Elkies28.K28Z043.datum658.translatedRoot
  t1 := Elkies28.K28Z043.datum659.translatedRoot
  t2 := Elkies28.K28Z043.datum660.translatedRoot
  exponent := Elkies28.K28Z043.datum658.exponent
  root0 := Elkies28.K28Z043.datum658.root
  root1 := Elkies28.K28Z043.datum659.root
  root2 := Elkies28.K28Z043.datum660.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91075, by decide⟩ ⟨91076, by decide⟩ ⟨91077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148844) = [(91075, 2), (91076, 2), (91077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum658 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum659 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum660 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum658 (mem455 Elkies28.K28Z043.datum658 hm0) ⟨91075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum659 (mem455 Elkies28.K28Z043.datum659 hm1) ⟨91076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum660 (mem455 Elkies28.K28Z043.datum660 hm2) ⟨91077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148844

namespace Row148845
local instance : Fact (Nat.Prime 1176737) := ⟨Elkies28.K28Z043.datum668.prime⟩
noncomputable def split : SplitData 1176737 where
  t0 := Elkies28.K28Z043.datum668.translatedRoot
  t1 := Elkies28.K28Z043.datum669.translatedRoot
  t2 := Elkies28.K28Z043.datum670.translatedRoot
  exponent := Elkies28.K28Z043.datum668.exponent
  root0 := Elkies28.K28Z043.datum668.root
  root1 := Elkies28.K28Z043.datum669.root
  root2 := Elkies28.K28Z043.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91085, by decide⟩ ⟨91086, by decide⟩ ⟨91087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148845) = [(91085, 2), (91086, 2), (91087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum668 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum669 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum670 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum668 (mem455 Elkies28.K28Z043.datum668 hm0) ⟨91085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum669 (mem455 Elkies28.K28Z043.datum669 hm1) ⟨91086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum670 (mem455 Elkies28.K28Z043.datum670 hm2) ⟨91087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148845

namespace Row148846
local instance : Fact (Nat.Prime 1176779) := ⟨Elkies28.K28Z043.datum671.prime⟩
noncomputable def split : SplitData 1176779 where
  t0 := Elkies28.K28Z043.datum671.translatedRoot
  t1 := Elkies28.K28Z043.datum672.translatedRoot
  t2 := Elkies28.K28Z043.datum673.translatedRoot
  exponent := Elkies28.K28Z043.datum671.exponent
  root0 := Elkies28.K28Z043.datum671.root
  root1 := Elkies28.K28Z043.datum672.root
  root2 := Elkies28.K28Z043.datum673.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91088, by decide⟩ ⟨91089, by decide⟩ ⟨91090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148846) = [(91088, 2), (91089, 2), (91090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum671 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum672 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum673 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum671 (mem455 Elkies28.K28Z043.datum671 hm0) ⟨91088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum672 (mem455 Elkies28.K28Z043.datum672 hm1) ⟨91089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum673 (mem455 Elkies28.K28Z043.datum673 hm2) ⟨91090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148846

namespace Row148847
local instance : Fact (Nat.Prime 1176911) := ⟨Elkies28.K28Z043.datum678.prime⟩
noncomputable def split : SplitData 1176911 where
  t0 := Elkies28.K28Z043.datum678.translatedRoot
  t1 := Elkies28.K28Z043.datum679.translatedRoot
  t2 := Elkies28.K28Z043.datum680.translatedRoot
  exponent := Elkies28.K28Z043.datum678.exponent
  root0 := Elkies28.K28Z043.datum678.root
  root1 := Elkies28.K28Z043.datum679.root
  root2 := Elkies28.K28Z043.datum680.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 148847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨91095, by decide⟩ ⟨91096, by decide⟩ ⟨91097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 148847) = [(91095, 2), (91096, 2), (91097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum678 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum679 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z043.datum680 ∈ Elkies28.K28C455.rawData := by simp [Elkies28.K28C455.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z043.datum678 (mem455 Elkies28.K28Z043.datum678 hm0) ⟨91095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum679 (mem455 Elkies28.K28Z043.datum679 hm1) ⟨91096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z043.datum680 (mem455 Elkies28.K28Z043.datum680 hm2) ⟨91097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row148847

def part000 : List (Fin 149155) := [rowFin 148748, rowFin 148749, rowFin 148750, rowFin 148751, rowFin 148752, rowFin 148753, rowFin 148754, rowFin 148755, rowFin 148756, rowFin 148757]

def part001 : List (Fin 149155) := [rowFin 148758, rowFin 148759, rowFin 148760, rowFin 148761, rowFin 148762, rowFin 148763, rowFin 148764, rowFin 148765, rowFin 148766, rowFin 148767]

def part002 : List (Fin 149155) := [rowFin 148768, rowFin 148769, rowFin 148770, rowFin 148771, rowFin 148772, rowFin 148773, rowFin 148774, rowFin 148775, rowFin 148776, rowFin 148777]

def part003 : List (Fin 149155) := [rowFin 148778, rowFin 148779, rowFin 148780, rowFin 148781, rowFin 148782, rowFin 148783, rowFin 148784, rowFin 148785, rowFin 148786, rowFin 148787]

def part004 : List (Fin 149155) := [rowFin 148788, rowFin 148789, rowFin 148790, rowFin 148791, rowFin 148792, rowFin 148793, rowFin 148794, rowFin 148795, rowFin 148796, rowFin 148797]

def part005 : List (Fin 149155) := [rowFin 148798, rowFin 148799, rowFin 148800, rowFin 148801, rowFin 148802, rowFin 148803, rowFin 148804, rowFin 148805, rowFin 148806, rowFin 148807]

def part006 : List (Fin 149155) := [rowFin 148808, rowFin 148809, rowFin 148810, rowFin 148811, rowFin 148812, rowFin 148813, rowFin 148814, rowFin 148815, rowFin 148816, rowFin 148817]

def part007 : List (Fin 149155) := [rowFin 148818, rowFin 148819, rowFin 148820, rowFin 148821, rowFin 148822, rowFin 148823, rowFin 148824, rowFin 148825, rowFin 148826, rowFin 148827]

def part008 : List (Fin 149155) := [rowFin 148828, rowFin 148829, rowFin 148830, rowFin 148831, rowFin 148832, rowFin 148833, rowFin 148834, rowFin 148835, rowFin 148836, rowFin 148837]

def part009 : List (Fin 149155) := [rowFin 148838, rowFin 148839, rowFin 148840, rowFin 148841, rowFin 148842, rowFin 148843, rowFin 148844, rowFin 148845, rowFin 148846, rowFin 148847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148748.done (And.intro Row148749.done (And.intro Row148750.done (And.intro Row148751.done (And.intro Row148752.done (And.intro Row148753.done (And.intro Row148754.done (And.intro Row148755.done (And.intro Row148756.done (Row148757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148758.done (And.intro Row148759.done (And.intro Row148760.done (And.intro Row148761.done (And.intro Row148762.done (And.intro Row148763.done (And.intro Row148764.done (And.intro Row148765.done (And.intro Row148766.done (Row148767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148768.done (And.intro Row148769.done (And.intro Row148770.done (And.intro Row148771.done (And.intro Row148772.done (And.intro Row148773.done (And.intro Row148774.done (And.intro Row148775.done (And.intro Row148776.done (Row148777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148778.done (And.intro Row148779.done (And.intro Row148780.done (And.intro Row148781.done (And.intro Row148782.done (And.intro Row148783.done (And.intro Row148784.done (And.intro Row148785.done (And.intro Row148786.done (Row148787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148788.done (And.intro Row148789.done (And.intro Row148790.done (And.intro Row148791.done (And.intro Row148792.done (And.intro Row148793.done (And.intro Row148794.done (And.intro Row148795.done (And.intro Row148796.done (Row148797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148798.done (And.intro Row148799.done (And.intro Row148800.done (And.intro Row148801.done (And.intro Row148802.done (And.intro Row148803.done (And.intro Row148804.done (And.intro Row148805.done (And.intro Row148806.done (Row148807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148808.done (And.intro Row148809.done (And.intro Row148810.done (And.intro Row148811.done (And.intro Row148812.done (And.intro Row148813.done (And.intro Row148814.done (And.intro Row148815.done (And.intro Row148816.done (Row148817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148818.done (And.intro Row148819.done (And.intro Row148820.done (And.intro Row148821.done (And.intro Row148822.done (And.intro Row148823.done (And.intro Row148824.done (And.intro Row148825.done (And.intro Row148826.done (Row148827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148828.done (And.intro Row148829.done (And.intro Row148830.done (And.intro Row148831.done (And.intro Row148832.done (And.intro Row148833.done (And.intro Row148834.done (And.intro Row148835.done (And.intro Row148836.done (Row148837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row148838.done (And.intro Row148839.done (And.intro Row148840.done (And.intro Row148841.done (And.intro Row148842.done (And.intro Row148843.done (And.intro Row148844.done (And.intro Row148845.done (And.intro Row148846.done (Row148847.done)))))))))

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
end Elkies28.ScalarShards.G152
