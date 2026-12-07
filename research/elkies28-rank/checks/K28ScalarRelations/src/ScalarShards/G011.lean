import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28R030
import roots.K28R031
import roots.K28R032
import roots.K28R033

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G011
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem030 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C030.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))))))

private lemma mem031 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C031.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N003.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))))))

private lemma mem032 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C032.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))

private lemma mem033 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C033.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N000.rawData,
    Elkies28.K28T00N004.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

namespace Row134648
local instance : Fact (Nat.Prime 60679) := ⟨Elkies28.K28R030.datum037.prime⟩
noncomputable def split : SplitData 60679 where
  t0 := Elkies28.K28R030.datum037.translatedRoot
  t1 := Elkies28.K28R030.datum038.translatedRoot
  t2 := Elkies28.K28R030.datum039.translatedRoot
  exponent := Elkies28.K28R030.datum037.exponent
  root0 := Elkies28.K28R030.datum037.root
  root1 := Elkies28.K28R030.datum038.root
  root2 := Elkies28.K28R030.datum039.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134648)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6054, by decide⟩ ⟨6055, by decide⟩ ⟨6056, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134648) = [(6054, 2), (6055, 2), (6056, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum037 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum038 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum039 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum037 (mem030 Elkies28.K28R030.datum037 hm0) ⟨6054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum038 (mem030 Elkies28.K28R030.datum038 hm1) ⟨6055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum039 (mem030 Elkies28.K28R030.datum039 hm2) ⟨6056, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134648

namespace Row134649
local instance : Fact (Nat.Prime 60757) := ⟨Elkies28.K28R030.datum043.prime⟩
noncomputable def split : SplitData 60757 where
  t0 := Elkies28.K28R030.datum043.translatedRoot
  t1 := Elkies28.K28R030.datum044.translatedRoot
  t2 := Elkies28.K28R030.datum045.translatedRoot
  exponent := Elkies28.K28R030.datum043.exponent
  root0 := Elkies28.K28R030.datum043.root
  root1 := Elkies28.K28R030.datum044.root
  root2 := Elkies28.K28R030.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134649)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6060, by decide⟩ ⟨6061, by decide⟩ ⟨6062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134649) = [(6060, 2), (6061, 2), (6062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum043 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum044 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum045 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum043 (mem030 Elkies28.K28R030.datum043 hm0) ⟨6060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum044 (mem030 Elkies28.K28R030.datum044 hm1) ⟨6061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum045 (mem030 Elkies28.K28R030.datum045 hm2) ⟨6062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134649

namespace Row134650
local instance : Fact (Nat.Prime 60917) := ⟨Elkies28.K28R030.datum055.prime⟩
noncomputable def split : SplitData 60917 where
  t0 := Elkies28.K28R030.datum055.translatedRoot
  t1 := Elkies28.K28R030.datum056.translatedRoot
  t2 := Elkies28.K28R030.datum057.translatedRoot
  exponent := Elkies28.K28R030.datum055.exponent
  root0 := Elkies28.K28R030.datum055.root
  root1 := Elkies28.K28R030.datum056.root
  root2 := Elkies28.K28R030.datum057.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134650)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6072, by decide⟩ ⟨6073, by decide⟩ ⟨6074, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134650) = [(6072, 2), (6073, 2), (6074, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum055 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum056 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum057 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum055 (mem030 Elkies28.K28R030.datum055 hm0) ⟨6072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum056 (mem030 Elkies28.K28R030.datum056 hm1) ⟨6073, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum057 (mem030 Elkies28.K28R030.datum057 hm2) ⟨6074, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134650

namespace Row134651
local instance : Fact (Nat.Prime 60943) := ⟨Elkies28.K28R030.datum059.prime⟩
noncomputable def split : SplitData 60943 where
  t0 := Elkies28.K28R030.datum059.translatedRoot
  t1 := Elkies28.K28R030.datum060.translatedRoot
  t2 := Elkies28.K28R030.datum061.translatedRoot
  exponent := Elkies28.K28R030.datum059.exponent
  root0 := Elkies28.K28R030.datum059.root
  root1 := Elkies28.K28R030.datum060.root
  root2 := Elkies28.K28R030.datum061.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134651)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6076, by decide⟩ ⟨6077, by decide⟩ ⟨6078, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134651) = [(6076, 2), (6077, 2), (6078, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum059 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum060 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum061 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum059 (mem030 Elkies28.K28R030.datum059 hm0) ⟨6076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum060 (mem030 Elkies28.K28R030.datum060 hm1) ⟨6077, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum061 (mem030 Elkies28.K28R030.datum061 hm2) ⟨6078, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134651

namespace Row134652
local instance : Fact (Nat.Prime 61001) := ⟨Elkies28.K28R030.datum063.prime⟩
noncomputable def split : SplitData 61001 where
  t0 := Elkies28.K28R030.datum063.translatedRoot
  t1 := Elkies28.K28R030.datum064.translatedRoot
  t2 := Elkies28.K28R030.datum065.translatedRoot
  exponent := Elkies28.K28R030.datum063.exponent
  root0 := Elkies28.K28R030.datum063.root
  root1 := Elkies28.K28R030.datum064.root
  root2 := Elkies28.K28R030.datum065.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134652)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6080, by decide⟩ ⟨6081, by decide⟩ ⟨6082, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134652) = [(6080, 2), (6081, 2), (6082, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum063 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum064 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum065 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum063 (mem030 Elkies28.K28R030.datum063 hm0) ⟨6080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum064 (mem030 Elkies28.K28R030.datum064 hm1) ⟨6081, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum065 (mem030 Elkies28.K28R030.datum065 hm2) ⟨6082, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134652

namespace Row134653
local instance : Fact (Nat.Prime 61031) := ⟨Elkies28.K28R030.datum067.prime⟩
noncomputable def split : SplitData 61031 where
  t0 := Elkies28.K28R030.datum067.translatedRoot
  t1 := Elkies28.K28R030.datum068.translatedRoot
  t2 := Elkies28.K28R030.datum069.translatedRoot
  exponent := Elkies28.K28R030.datum067.exponent
  root0 := Elkies28.K28R030.datum067.root
  root1 := Elkies28.K28R030.datum068.root
  root2 := Elkies28.K28R030.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134653)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6084, by decide⟩ ⟨6085, by decide⟩ ⟨6086, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134653) = [(6084, 2), (6085, 2), (6086, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum067 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum068 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum069 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum067 (mem030 Elkies28.K28R030.datum067 hm0) ⟨6084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum068 (mem030 Elkies28.K28R030.datum068 hm1) ⟨6085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum069 (mem030 Elkies28.K28R030.datum069 hm2) ⟨6086, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134653

namespace Row134654
local instance : Fact (Nat.Prime 61051) := ⟨Elkies28.K28R030.datum071.prime⟩
noncomputable def split : SplitData 61051 where
  t0 := Elkies28.K28R030.datum071.translatedRoot
  t1 := Elkies28.K28R030.datum072.translatedRoot
  t2 := Elkies28.K28R030.datum073.translatedRoot
  exponent := Elkies28.K28R030.datum071.exponent
  root0 := Elkies28.K28R030.datum071.root
  root1 := Elkies28.K28R030.datum072.root
  root2 := Elkies28.K28R030.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134654)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6088, by decide⟩ ⟨6089, by decide⟩ ⟨6090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134654) = [(6088, 2), (6089, 2), (6090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum071 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum072 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum073 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum071 (mem030 Elkies28.K28R030.datum071 hm0) ⟨6088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum072 (mem030 Elkies28.K28R030.datum072 hm1) ⟨6089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum073 (mem030 Elkies28.K28R030.datum073 hm2) ⟨6090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134654

namespace Row134655
local instance : Fact (Nat.Prime 61153) := ⟨Elkies28.K28R030.datum078.prime⟩
noncomputable def split : SplitData 61153 where
  t0 := Elkies28.K28R030.datum078.translatedRoot
  t1 := Elkies28.K28R030.datum079.translatedRoot
  t2 := Elkies28.K28R030.datum080.translatedRoot
  exponent := Elkies28.K28R030.datum078.exponent
  root0 := Elkies28.K28R030.datum078.root
  root1 := Elkies28.K28R030.datum079.root
  root2 := Elkies28.K28R030.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134655)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6095, by decide⟩ ⟨6096, by decide⟩ ⟨6097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134655) = [(6095, 2), (6096, 2), (6097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum078 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum079 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum080 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum078 (mem030 Elkies28.K28R030.datum078 hm0) ⟨6095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum079 (mem030 Elkies28.K28R030.datum079 hm1) ⟨6096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum080 (mem030 Elkies28.K28R030.datum080 hm2) ⟨6097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134655

namespace Row134656
local instance : Fact (Nat.Prime 61169) := ⟨Elkies28.K28R030.datum081.prime⟩
noncomputable def split : SplitData 61169 where
  t0 := Elkies28.K28R030.datum081.translatedRoot
  t1 := Elkies28.K28R030.datum082.translatedRoot
  t2 := Elkies28.K28R030.datum083.translatedRoot
  exponent := Elkies28.K28R030.datum081.exponent
  root0 := Elkies28.K28R030.datum081.root
  root1 := Elkies28.K28R030.datum082.root
  root2 := Elkies28.K28R030.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134656)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6098, by decide⟩ ⟨6099, by decide⟩ ⟨6100, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134656) = [(6098, 2), (6099, 2), (6100, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum081 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum082 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum083 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum081 (mem030 Elkies28.K28R030.datum081 hm0) ⟨6098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum082 (mem030 Elkies28.K28R030.datum082 hm1) ⟨6099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum083 (mem030 Elkies28.K28R030.datum083 hm2) ⟨6100, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134656

namespace Row134657
local instance : Fact (Nat.Prime 61211) := ⟨Elkies28.K28R030.datum084.prime⟩
noncomputable def split : SplitData 61211 where
  t0 := Elkies28.K28R030.datum084.translatedRoot
  t1 := Elkies28.K28R030.datum085.translatedRoot
  t2 := Elkies28.K28R030.datum086.translatedRoot
  exponent := Elkies28.K28R030.datum084.exponent
  root0 := Elkies28.K28R030.datum084.root
  root1 := Elkies28.K28R030.datum085.root
  root2 := Elkies28.K28R030.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134657)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6101, by decide⟩ ⟨6102, by decide⟩ ⟨6103, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134657) = [(6101, 2), (6102, 2), (6103, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum084 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum085 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum086 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum084 (mem030 Elkies28.K28R030.datum084 hm0) ⟨6101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum085 (mem030 Elkies28.K28R030.datum085 hm1) ⟨6102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum086 (mem030 Elkies28.K28R030.datum086 hm2) ⟨6103, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134657

namespace Row134658
local instance : Fact (Nat.Prime 61223) := ⟨Elkies28.K28R030.datum087.prime⟩
noncomputable def split : SplitData 61223 where
  t0 := Elkies28.K28R030.datum087.translatedRoot
  t1 := Elkies28.K28R030.datum088.translatedRoot
  t2 := Elkies28.K28R030.datum089.translatedRoot
  exponent := Elkies28.K28R030.datum087.exponent
  root0 := Elkies28.K28R030.datum087.root
  root1 := Elkies28.K28R030.datum088.root
  root2 := Elkies28.K28R030.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134658)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6104, by decide⟩ ⟨6105, by decide⟩ ⟨6106, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134658) = [(6104, 2), (6105, 2), (6106, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum087 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum088 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum089 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum087 (mem030 Elkies28.K28R030.datum087 hm0) ⟨6104, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum088 (mem030 Elkies28.K28R030.datum088 hm1) ⟨6105, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum089 (mem030 Elkies28.K28R030.datum089 hm2) ⟨6106, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134658

namespace Row134659
local instance : Fact (Nat.Prime 61331) := ⟨Elkies28.K28R030.datum093.prime⟩
noncomputable def split : SplitData 61331 where
  t0 := Elkies28.K28R030.datum093.translatedRoot
  t1 := Elkies28.K28R030.datum094.translatedRoot
  t2 := Elkies28.K28R030.datum095.translatedRoot
  exponent := Elkies28.K28R030.datum093.exponent
  root0 := Elkies28.K28R030.datum093.root
  root1 := Elkies28.K28R030.datum094.root
  root2 := Elkies28.K28R030.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134659)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6110, by decide⟩ ⟨6111, by decide⟩ ⟨6112, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134659) = [(6110, 2), (6111, 2), (6112, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum093 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum094 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum095 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum093 (mem030 Elkies28.K28R030.datum093 hm0) ⟨6110, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum094 (mem030 Elkies28.K28R030.datum094 hm1) ⟨6111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum095 (mem030 Elkies28.K28R030.datum095 hm2) ⟨6112, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134659

namespace Row134660
local instance : Fact (Nat.Prime 61339) := ⟨Elkies28.K28R030.datum097.prime⟩
noncomputable def split : SplitData 61339 where
  t0 := Elkies28.K28R030.datum097.translatedRoot
  t1 := Elkies28.K28R030.datum098.translatedRoot
  t2 := Elkies28.K28R030.datum099.translatedRoot
  exponent := Elkies28.K28R030.datum097.exponent
  root0 := Elkies28.K28R030.datum097.root
  root1 := Elkies28.K28R030.datum098.root
  root2 := Elkies28.K28R030.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134660)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6114, by decide⟩ ⟨6115, by decide⟩ ⟨6116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134660) = [(6114, 2), (6115, 2), (6116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum097 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum098 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum099 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum097 (mem030 Elkies28.K28R030.datum097 hm0) ⟨6114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum098 (mem030 Elkies28.K28R030.datum098 hm1) ⟨6115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum099 (mem030 Elkies28.K28R030.datum099 hm2) ⟨6116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134660

namespace Row134661
local instance : Fact (Nat.Prime 61343) := ⟨Elkies28.K28R030.datum100.prime⟩
noncomputable def split : SplitData 61343 where
  t0 := Elkies28.K28R030.datum100.translatedRoot
  t1 := Elkies28.K28R030.datum101.translatedRoot
  t2 := Elkies28.K28R030.datum102.translatedRoot
  exponent := Elkies28.K28R030.datum100.exponent
  root0 := Elkies28.K28R030.datum100.root
  root1 := Elkies28.K28R030.datum101.root
  root2 := Elkies28.K28R030.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134661)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6117, by decide⟩ ⟨6118, by decide⟩ ⟨6119, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134661) = [(6117, 2), (6118, 2), (6119, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum100 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum101 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum102 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum100 (mem030 Elkies28.K28R030.datum100 hm0) ⟨6117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum101 (mem030 Elkies28.K28R030.datum101 hm1) ⟨6118, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum102 (mem030 Elkies28.K28R030.datum102 hm2) ⟨6119, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134661

namespace Row134662
local instance : Fact (Nat.Prime 61463) := ⟨Elkies28.K28R030.datum110.prime⟩
noncomputable def split : SplitData 61463 where
  t0 := Elkies28.K28R030.datum110.translatedRoot
  t1 := Elkies28.K28R030.datum111.translatedRoot
  t2 := Elkies28.K28R030.datum112.translatedRoot
  exponent := Elkies28.K28R030.datum110.exponent
  root0 := Elkies28.K28R030.datum110.root
  root1 := Elkies28.K28R030.datum111.root
  root2 := Elkies28.K28R030.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134662)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6127, by decide⟩ ⟨6128, by decide⟩ ⟨6129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134662) = [(6127, 2), (6128, 2), (6129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum110 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum111 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum112 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum110 (mem030 Elkies28.K28R030.datum110 hm0) ⟨6127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum111 (mem030 Elkies28.K28R030.datum111 hm1) ⟨6128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum112 (mem030 Elkies28.K28R030.datum112 hm2) ⟨6129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134662

namespace Row134663
local instance : Fact (Nat.Prime 61471) := ⟨Elkies28.K28R030.datum113.prime⟩
noncomputable def split : SplitData 61471 where
  t0 := Elkies28.K28R030.datum113.translatedRoot
  t1 := Elkies28.K28R030.datum114.translatedRoot
  t2 := Elkies28.K28R030.datum115.translatedRoot
  exponent := Elkies28.K28R030.datum113.exponent
  root0 := Elkies28.K28R030.datum113.root
  root1 := Elkies28.K28R030.datum114.root
  root2 := Elkies28.K28R030.datum115.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134663)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6130, by decide⟩ ⟨6131, by decide⟩ ⟨6132, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134663) = [(6130, 2), (6131, 2), (6132, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum113 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum114 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum115 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum113 (mem030 Elkies28.K28R030.datum113 hm0) ⟨6130, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum114 (mem030 Elkies28.K28R030.datum114 hm1) ⟨6131, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum115 (mem030 Elkies28.K28R030.datum115 hm2) ⟨6132, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134663

namespace Row134664
local instance : Fact (Nat.Prime 61603) := ⟨Elkies28.K28R030.datum124.prime⟩
noncomputable def split : SplitData 61603 where
  t0 := Elkies28.K28R030.datum124.translatedRoot
  t1 := Elkies28.K28R030.datum125.translatedRoot
  t2 := Elkies28.K28R030.datum126.translatedRoot
  exponent := Elkies28.K28R030.datum124.exponent
  root0 := Elkies28.K28R030.datum124.root
  root1 := Elkies28.K28R030.datum125.root
  root2 := Elkies28.K28R030.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134664)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6141, by decide⟩ ⟨6142, by decide⟩ ⟨6143, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134664) = [(6141, 2), (6142, 2), (6143, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum124 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum125 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum126 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum124 (mem030 Elkies28.K28R030.datum124 hm0) ⟨6141, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum125 (mem030 Elkies28.K28R030.datum125 hm1) ⟨6142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum126 (mem030 Elkies28.K28R030.datum126 hm2) ⟨6143, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134664

namespace Row134665
local instance : Fact (Nat.Prime 61681) := ⟨Elkies28.K28R030.datum132.prime⟩
noncomputable def split : SplitData 61681 where
  t0 := Elkies28.K28R030.datum132.translatedRoot
  t1 := Elkies28.K28R030.datum133.translatedRoot
  t2 := Elkies28.K28R030.datum134.translatedRoot
  exponent := Elkies28.K28R030.datum132.exponent
  root0 := Elkies28.K28R030.datum132.root
  root1 := Elkies28.K28R030.datum133.root
  root2 := Elkies28.K28R030.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134665)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6149, by decide⟩ ⟨6150, by decide⟩ ⟨6151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134665) = [(6149, 2), (6150, 2), (6151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum132 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum133 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum134 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum132 (mem030 Elkies28.K28R030.datum132 hm0) ⟨6149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum133 (mem030 Elkies28.K28R030.datum133 hm1) ⟨6150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum134 (mem030 Elkies28.K28R030.datum134 hm2) ⟨6151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134665

namespace Row134666
local instance : Fact (Nat.Prime 61751) := ⟨Elkies28.K28R030.datum137.prime⟩
noncomputable def split : SplitData 61751 where
  t0 := Elkies28.K28R030.datum137.translatedRoot
  t1 := Elkies28.K28R030.datum138.translatedRoot
  t2 := Elkies28.K28R030.datum139.translatedRoot
  exponent := Elkies28.K28R030.datum137.exponent
  root0 := Elkies28.K28R030.datum137.root
  root1 := Elkies28.K28R030.datum138.root
  root2 := Elkies28.K28R030.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134666)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6154, by decide⟩ ⟨6155, by decide⟩ ⟨6156, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134666) = [(6154, 2), (6155, 2), (6156, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum137 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum138 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum139 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum137 (mem030 Elkies28.K28R030.datum137 hm0) ⟨6154, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum138 (mem030 Elkies28.K28R030.datum138 hm1) ⟨6155, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum139 (mem030 Elkies28.K28R030.datum139 hm2) ⟨6156, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134666

namespace Row134667
local instance : Fact (Nat.Prime 61781) := ⟨Elkies28.K28R030.datum141.prime⟩
noncomputable def split : SplitData 61781 where
  t0 := Elkies28.K28R030.datum141.translatedRoot
  t1 := Elkies28.K28R030.datum142.translatedRoot
  t2 := Elkies28.K28R030.datum143.translatedRoot
  exponent := Elkies28.K28R030.datum141.exponent
  root0 := Elkies28.K28R030.datum141.root
  root1 := Elkies28.K28R030.datum142.root
  root2 := Elkies28.K28R030.datum143.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134667)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6158, by decide⟩ ⟨6159, by decide⟩ ⟨6160, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134667) = [(6158, 2), (6159, 2), (6160, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum141 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum142 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum143 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum141 (mem030 Elkies28.K28R030.datum141 hm0) ⟨6158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum142 (mem030 Elkies28.K28R030.datum142 hm1) ⟨6159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum143 (mem030 Elkies28.K28R030.datum143 hm2) ⟨6160, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134667

namespace Row134668
local instance : Fact (Nat.Prime 61837) := ⟨Elkies28.K28R030.datum145.prime⟩
noncomputable def split : SplitData 61837 where
  t0 := Elkies28.K28R030.datum145.translatedRoot
  t1 := Elkies28.K28R030.datum146.translatedRoot
  t2 := Elkies28.K28R030.datum147.translatedRoot
  exponent := Elkies28.K28R030.datum145.exponent
  root0 := Elkies28.K28R030.datum145.root
  root1 := Elkies28.K28R030.datum146.root
  root2 := Elkies28.K28R030.datum147.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134668)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6162, by decide⟩ ⟨6163, by decide⟩ ⟨6164, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134668) = [(6162, 2), (6163, 2), (6164, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum145 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum146 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum147 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum145 (mem030 Elkies28.K28R030.datum145 hm0) ⟨6162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum146 (mem030 Elkies28.K28R030.datum146 hm1) ⟨6163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum147 (mem030 Elkies28.K28R030.datum147 hm2) ⟨6164, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134668

namespace Row134669
local instance : Fact (Nat.Prime 61843) := ⟨Elkies28.K28R030.datum148.prime⟩
noncomputable def split : SplitData 61843 where
  t0 := Elkies28.K28R030.datum148.translatedRoot
  t1 := Elkies28.K28R030.datum149.translatedRoot
  t2 := Elkies28.K28R030.datum150.translatedRoot
  exponent := Elkies28.K28R030.datum148.exponent
  root0 := Elkies28.K28R030.datum148.root
  root1 := Elkies28.K28R030.datum149.root
  root2 := Elkies28.K28R030.datum150.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134669)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6165, by decide⟩ ⟨6166, by decide⟩ ⟨6167, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134669) = [(6165, 2), (6166, 2), (6167, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum148 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum149 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum150 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum148 (mem030 Elkies28.K28R030.datum148 hm0) ⟨6165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum149 (mem030 Elkies28.K28R030.datum149 hm1) ⟨6166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum150 (mem030 Elkies28.K28R030.datum150 hm2) ⟨6167, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134669

namespace Row134670
local instance : Fact (Nat.Prime 61879) := ⟨Elkies28.K28R030.datum152.prime⟩
noncomputable def split : SplitData 61879 where
  t0 := Elkies28.K28R030.datum152.translatedRoot
  t1 := Elkies28.K28R030.datum153.translatedRoot
  t2 := Elkies28.K28R030.datum154.translatedRoot
  exponent := Elkies28.K28R030.datum152.exponent
  root0 := Elkies28.K28R030.datum152.root
  root1 := Elkies28.K28R030.datum153.root
  root2 := Elkies28.K28R030.datum154.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134670)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6169, by decide⟩ ⟨6170, by decide⟩ ⟨6171, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134670) = [(6169, 2), (6170, 2), (6171, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum152 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum153 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum154 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum152 (mem030 Elkies28.K28R030.datum152 hm0) ⟨6169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum153 (mem030 Elkies28.K28R030.datum153 hm1) ⟨6170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum154 (mem030 Elkies28.K28R030.datum154 hm2) ⟨6171, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134670

namespace Row134671
local instance : Fact (Nat.Prime 62143) := ⟨Elkies28.K28R030.datum169.prime⟩
noncomputable def split : SplitData 62143 where
  t0 := Elkies28.K28R030.datum169.translatedRoot
  t1 := Elkies28.K28R030.datum170.translatedRoot
  t2 := Elkies28.K28R030.datum171.translatedRoot
  exponent := Elkies28.K28R030.datum169.exponent
  root0 := Elkies28.K28R030.datum169.root
  root1 := Elkies28.K28R030.datum170.root
  root2 := Elkies28.K28R030.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134671)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6186, by decide⟩ ⟨6187, by decide⟩ ⟨6188, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134671) = [(6186, 2), (6187, 2), (6188, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum169 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum170 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum171 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum169 (mem030 Elkies28.K28R030.datum169 hm0) ⟨6186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum170 (mem030 Elkies28.K28R030.datum170 hm1) ⟨6187, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum171 (mem030 Elkies28.K28R030.datum171 hm2) ⟨6188, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134671

namespace Row134672
local instance : Fact (Nat.Prime 62171) := ⟨Elkies28.K28R030.datum172.prime⟩
noncomputable def split : SplitData 62171 where
  t0 := Elkies28.K28R030.datum172.translatedRoot
  t1 := Elkies28.K28R030.datum173.translatedRoot
  t2 := Elkies28.K28R030.datum174.translatedRoot
  exponent := Elkies28.K28R030.datum172.exponent
  root0 := Elkies28.K28R030.datum172.root
  root1 := Elkies28.K28R030.datum173.root
  root2 := Elkies28.K28R030.datum174.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134672)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6189, by decide⟩ ⟨6190, by decide⟩ ⟨6191, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134672) = [(6189, 2), (6190, 2), (6191, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum172 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum173 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum174 ∈ Elkies28.K28C030.rawData := by simp [Elkies28.K28C030.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum172 (mem030 Elkies28.K28R030.datum172 hm0) ⟨6189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum173 (mem030 Elkies28.K28R030.datum173 hm1) ⟨6190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum174 (mem030 Elkies28.K28R030.datum174 hm2) ⟨6191, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134672

namespace Row134673
local instance : Fact (Nat.Prime 62483) := ⟨Elkies28.K28R030.datum193.prime⟩
noncomputable def split : SplitData 62483 where
  t0 := Elkies28.K28R030.datum193.translatedRoot
  t1 := Elkies28.K28R030.datum194.translatedRoot
  t2 := Elkies28.K28R030.datum195.translatedRoot
  exponent := Elkies28.K28R030.datum193.exponent
  root0 := Elkies28.K28R030.datum193.root
  root1 := Elkies28.K28R030.datum194.root
  root2 := Elkies28.K28R030.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134673)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6210, by decide⟩ ⟨6211, by decide⟩ ⟨6212, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134673) = [(6210, 2), (6211, 2), (6212, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum193 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum194 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R030.datum195 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R030.datum193 (mem031 Elkies28.K28R030.datum193 hm0) ⟨6210, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum194 (mem031 Elkies28.K28R030.datum194 hm1) ⟨6211, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R030.datum195 (mem031 Elkies28.K28R030.datum195 hm2) ⟨6212, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134673

namespace Row134674
local instance : Fact (Nat.Prime 62603) := ⟨Elkies28.K28R031.datum005.prime⟩
noncomputable def split : SplitData 62603 where
  t0 := Elkies28.K28R031.datum005.translatedRoot
  t1 := Elkies28.K28R031.datum006.translatedRoot
  t2 := Elkies28.K28R031.datum007.translatedRoot
  exponent := Elkies28.K28R031.datum005.exponent
  root0 := Elkies28.K28R031.datum005.root
  root1 := Elkies28.K28R031.datum006.root
  root2 := Elkies28.K28R031.datum007.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134674)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6222, by decide⟩ ⟨6223, by decide⟩ ⟨6224, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134674) = [(6222, 2), (6223, 2), (6224, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum005 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum006 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum007 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum005 (mem031 Elkies28.K28R031.datum005 hm0) ⟨6222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum006 (mem031 Elkies28.K28R031.datum006 hm1) ⟨6223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum007 (mem031 Elkies28.K28R031.datum007 hm2) ⟨6224, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134674

namespace Row134675
local instance : Fact (Nat.Prime 62627) := ⟨Elkies28.K28R031.datum009.prime⟩
noncomputable def split : SplitData 62627 where
  t0 := Elkies28.K28R031.datum009.translatedRoot
  t1 := Elkies28.K28R031.datum010.translatedRoot
  t2 := Elkies28.K28R031.datum011.translatedRoot
  exponent := Elkies28.K28R031.datum009.exponent
  root0 := Elkies28.K28R031.datum009.root
  root1 := Elkies28.K28R031.datum010.root
  root2 := Elkies28.K28R031.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134675)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6226, by decide⟩ ⟨6227, by decide⟩ ⟨6228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134675) = [(6226, 2), (6227, 2), (6228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum009 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum010 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum011 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum009 (mem031 Elkies28.K28R031.datum009 hm0) ⟨6226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum010 (mem031 Elkies28.K28R031.datum010 hm1) ⟨6227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum011 (mem031 Elkies28.K28R031.datum011 hm2) ⟨6228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134675

namespace Row134676
local instance : Fact (Nat.Prime 62827) := ⟨Elkies28.K28R031.datum021.prime⟩
noncomputable def split : SplitData 62827 where
  t0 := Elkies28.K28R031.datum021.translatedRoot
  t1 := Elkies28.K28R031.datum022.translatedRoot
  t2 := Elkies28.K28R031.datum023.translatedRoot
  exponent := Elkies28.K28R031.datum021.exponent
  root0 := Elkies28.K28R031.datum021.root
  root1 := Elkies28.K28R031.datum022.root
  root2 := Elkies28.K28R031.datum023.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134676)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6238, by decide⟩ ⟨6239, by decide⟩ ⟨6240, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134676) = [(6238, 2), (6239, 2), (6240, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum021 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum022 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum023 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum021 (mem031 Elkies28.K28R031.datum021 hm0) ⟨6238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum022 (mem031 Elkies28.K28R031.datum022 hm1) ⟨6239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum023 (mem031 Elkies28.K28R031.datum023 hm2) ⟨6240, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134676

namespace Row134677
local instance : Fact (Nat.Prime 62869) := ⟨Elkies28.K28R031.datum025.prime⟩
noncomputable def split : SplitData 62869 where
  t0 := Elkies28.K28R031.datum025.translatedRoot
  t1 := Elkies28.K28R031.datum026.translatedRoot
  t2 := Elkies28.K28R031.datum027.translatedRoot
  exponent := Elkies28.K28R031.datum025.exponent
  root0 := Elkies28.K28R031.datum025.root
  root1 := Elkies28.K28R031.datum026.root
  root2 := Elkies28.K28R031.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134677)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6242, by decide⟩ ⟨6243, by decide⟩ ⟨6244, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134677) = [(6242, 2), (6243, 2), (6244, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum025 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum026 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum027 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum025 (mem031 Elkies28.K28R031.datum025 hm0) ⟨6242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum026 (mem031 Elkies28.K28R031.datum026 hm1) ⟨6243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum027 (mem031 Elkies28.K28R031.datum027 hm2) ⟨6244, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134677

namespace Row134678
local instance : Fact (Nat.Prime 62903) := ⟨Elkies28.K28R031.datum029.prime⟩
noncomputable def split : SplitData 62903 where
  t0 := Elkies28.K28R031.datum029.translatedRoot
  t1 := Elkies28.K28R031.datum030.translatedRoot
  t2 := Elkies28.K28R031.datum031.translatedRoot
  exponent := Elkies28.K28R031.datum029.exponent
  root0 := Elkies28.K28R031.datum029.root
  root1 := Elkies28.K28R031.datum030.root
  root2 := Elkies28.K28R031.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134678)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6246, by decide⟩ ⟨6247, by decide⟩ ⟨6248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134678) = [(6246, 2), (6247, 2), (6248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum029 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum030 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum031 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum029 (mem031 Elkies28.K28R031.datum029 hm0) ⟨6246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum030 (mem031 Elkies28.K28R031.datum030 hm1) ⟨6247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum031 (mem031 Elkies28.K28R031.datum031 hm2) ⟨6248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134678

namespace Row134679
local instance : Fact (Nat.Prime 63029) := ⟨Elkies28.K28R031.datum039.prime⟩
noncomputable def split : SplitData 63029 where
  t0 := Elkies28.K28R031.datum039.translatedRoot
  t1 := Elkies28.K28R031.datum040.translatedRoot
  t2 := Elkies28.K28R031.datum041.translatedRoot
  exponent := Elkies28.K28R031.datum039.exponent
  root0 := Elkies28.K28R031.datum039.root
  root1 := Elkies28.K28R031.datum040.root
  root2 := Elkies28.K28R031.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134679)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6256, by decide⟩ ⟨6257, by decide⟩ ⟨6258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134679) = [(6256, 2), (6257, 2), (6258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum039 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum040 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum041 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum039 (mem031 Elkies28.K28R031.datum039 hm0) ⟨6256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum040 (mem031 Elkies28.K28R031.datum040 hm1) ⟨6257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum041 (mem031 Elkies28.K28R031.datum041 hm2) ⟨6258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134679

namespace Row134680
local instance : Fact (Nat.Prime 63097) := ⟨Elkies28.K28R031.datum046.prime⟩
noncomputable def split : SplitData 63097 where
  t0 := Elkies28.K28R031.datum046.translatedRoot
  t1 := Elkies28.K28R031.datum047.translatedRoot
  t2 := Elkies28.K28R031.datum048.translatedRoot
  exponent := Elkies28.K28R031.datum046.exponent
  root0 := Elkies28.K28R031.datum046.root
  root1 := Elkies28.K28R031.datum047.root
  root2 := Elkies28.K28R031.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134680)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6263, by decide⟩ ⟨6264, by decide⟩ ⟨6265, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134680) = [(6263, 2), (6264, 2), (6265, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum046 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum047 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum048 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum046 (mem031 Elkies28.K28R031.datum046 hm0) ⟨6263, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum047 (mem031 Elkies28.K28R031.datum047 hm1) ⟨6264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum048 (mem031 Elkies28.K28R031.datum048 hm2) ⟨6265, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134680

namespace Row134681
local instance : Fact (Nat.Prime 63103) := ⟨Elkies28.K28R031.datum049.prime⟩
noncomputable def split : SplitData 63103 where
  t0 := Elkies28.K28R031.datum049.translatedRoot
  t1 := Elkies28.K28R031.datum050.translatedRoot
  t2 := Elkies28.K28R031.datum051.translatedRoot
  exponent := Elkies28.K28R031.datum049.exponent
  root0 := Elkies28.K28R031.datum049.root
  root1 := Elkies28.K28R031.datum050.root
  root2 := Elkies28.K28R031.datum051.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134681)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6266, by decide⟩ ⟨6267, by decide⟩ ⟨6268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134681) = [(6266, 2), (6267, 2), (6268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum049 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum050 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum051 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum049 (mem031 Elkies28.K28R031.datum049 hm0) ⟨6266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum050 (mem031 Elkies28.K28R031.datum050 hm1) ⟨6267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum051 (mem031 Elkies28.K28R031.datum051 hm2) ⟨6268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134681

namespace Row134682
local instance : Fact (Nat.Prime 63113) := ⟨Elkies28.K28R031.datum052.prime⟩
noncomputable def split : SplitData 63113 where
  t0 := Elkies28.K28R031.datum052.translatedRoot
  t1 := Elkies28.K28R031.datum053.translatedRoot
  t2 := Elkies28.K28R031.datum054.translatedRoot
  exponent := Elkies28.K28R031.datum052.exponent
  root0 := Elkies28.K28R031.datum052.root
  root1 := Elkies28.K28R031.datum053.root
  root2 := Elkies28.K28R031.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134682)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6269, by decide⟩ ⟨6270, by decide⟩ ⟨6271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134682) = [(6269, 2), (6270, 2), (6271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum052 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum053 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum054 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum052 (mem031 Elkies28.K28R031.datum052 hm0) ⟨6269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum053 (mem031 Elkies28.K28R031.datum053 hm1) ⟨6270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum054 (mem031 Elkies28.K28R031.datum054 hm2) ⟨6271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134682

namespace Row134683
local instance : Fact (Nat.Prime 63277) := ⟨Elkies28.K28R031.datum062.prime⟩
noncomputable def split : SplitData 63277 where
  t0 := Elkies28.K28R031.datum062.translatedRoot
  t1 := Elkies28.K28R031.datum063.translatedRoot
  t2 := Elkies28.K28R031.datum064.translatedRoot
  exponent := Elkies28.K28R031.datum062.exponent
  root0 := Elkies28.K28R031.datum062.root
  root1 := Elkies28.K28R031.datum063.root
  root2 := Elkies28.K28R031.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134683)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6279, by decide⟩ ⟨6280, by decide⟩ ⟨6281, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134683) = [(6279, 2), (6280, 2), (6281, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum062 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum063 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum064 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum062 (mem031 Elkies28.K28R031.datum062 hm0) ⟨6279, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum063 (mem031 Elkies28.K28R031.datum063 hm1) ⟨6280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum064 (mem031 Elkies28.K28R031.datum064 hm2) ⟨6281, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134683

namespace Row134684
local instance : Fact (Nat.Prime 63313) := ⟨Elkies28.K28R031.datum068.prime⟩
noncomputable def split : SplitData 63313 where
  t0 := Elkies28.K28R031.datum068.translatedRoot
  t1 := Elkies28.K28R031.datum069.translatedRoot
  t2 := Elkies28.K28R031.datum070.translatedRoot
  exponent := Elkies28.K28R031.datum068.exponent
  root0 := Elkies28.K28R031.datum068.root
  root1 := Elkies28.K28R031.datum069.root
  root2 := Elkies28.K28R031.datum070.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134684)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6285, by decide⟩ ⟨6286, by decide⟩ ⟨6287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134684) = [(6285, 2), (6286, 2), (6287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum068 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum069 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum070 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum068 (mem031 Elkies28.K28R031.datum068 hm0) ⟨6285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum069 (mem031 Elkies28.K28R031.datum069 hm1) ⟨6286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum070 (mem031 Elkies28.K28R031.datum070 hm2) ⟨6287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134684

namespace Row134685
local instance : Fact (Nat.Prime 63443) := ⟨Elkies28.K28R031.datum080.prime⟩
noncomputable def split : SplitData 63443 where
  t0 := Elkies28.K28R031.datum080.translatedRoot
  t1 := Elkies28.K28R031.datum081.translatedRoot
  t2 := Elkies28.K28R031.datum082.translatedRoot
  exponent := Elkies28.K28R031.datum080.exponent
  root0 := Elkies28.K28R031.datum080.root
  root1 := Elkies28.K28R031.datum081.root
  root2 := Elkies28.K28R031.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134685)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6297, by decide⟩ ⟨6298, by decide⟩ ⟨6299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134685) = [(6297, 2), (6298, 2), (6299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum080 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum081 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum082 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum080 (mem031 Elkies28.K28R031.datum080 hm0) ⟨6297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum081 (mem031 Elkies28.K28R031.datum081 hm1) ⟨6298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum082 (mem031 Elkies28.K28R031.datum082 hm2) ⟨6299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134685

namespace Row134686
local instance : Fact (Nat.Prime 63559) := ⟨Elkies28.K28R031.datum088.prime⟩
noncomputable def split : SplitData 63559 where
  t0 := Elkies28.K28R031.datum088.translatedRoot
  t1 := Elkies28.K28R031.datum089.translatedRoot
  t2 := Elkies28.K28R031.datum090.translatedRoot
  exponent := Elkies28.K28R031.datum088.exponent
  root0 := Elkies28.K28R031.datum088.root
  root1 := Elkies28.K28R031.datum089.root
  root2 := Elkies28.K28R031.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134686)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6305, by decide⟩ ⟨6306, by decide⟩ ⟨6307, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134686) = [(6305, 2), (6306, 2), (6307, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum088 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum089 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum090 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum088 (mem031 Elkies28.K28R031.datum088 hm0) ⟨6305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum089 (mem031 Elkies28.K28R031.datum089 hm1) ⟨6306, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum090 (mem031 Elkies28.K28R031.datum090 hm2) ⟨6307, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134686

namespace Row134687
local instance : Fact (Nat.Prime 63577) := ⟨Elkies28.K28R031.datum091.prime⟩
noncomputable def split : SplitData 63577 where
  t0 := Elkies28.K28R031.datum091.translatedRoot
  t1 := Elkies28.K28R031.datum092.translatedRoot
  t2 := Elkies28.K28R031.datum093.translatedRoot
  exponent := Elkies28.K28R031.datum091.exponent
  root0 := Elkies28.K28R031.datum091.root
  root1 := Elkies28.K28R031.datum092.root
  root2 := Elkies28.K28R031.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134687)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6308, by decide⟩ ⟨6309, by decide⟩ ⟨6310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134687) = [(6308, 2), (6309, 2), (6310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum091 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum092 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum093 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum091 (mem031 Elkies28.K28R031.datum091 hm0) ⟨6308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum092 (mem031 Elkies28.K28R031.datum092 hm1) ⟨6309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum093 (mem031 Elkies28.K28R031.datum093 hm2) ⟨6310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134687

namespace Row134688
local instance : Fact (Nat.Prime 63611) := ⟨Elkies28.K28R031.datum096.prime⟩
noncomputable def split : SplitData 63611 where
  t0 := Elkies28.K28R031.datum096.translatedRoot
  t1 := Elkies28.K28R031.datum097.translatedRoot
  t2 := Elkies28.K28R031.datum098.translatedRoot
  exponent := Elkies28.K28R031.datum096.exponent
  root0 := Elkies28.K28R031.datum096.root
  root1 := Elkies28.K28R031.datum097.root
  root2 := Elkies28.K28R031.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134688)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6313, by decide⟩ ⟨6314, by decide⟩ ⟨6315, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134688) = [(6313, 2), (6314, 2), (6315, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum096 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum097 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum098 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum096 (mem031 Elkies28.K28R031.datum096 hm0) ⟨6313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum097 (mem031 Elkies28.K28R031.datum097 hm1) ⟨6314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum098 (mem031 Elkies28.K28R031.datum098 hm2) ⟨6315, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134688

namespace Row134689
local instance : Fact (Nat.Prime 63691) := ⟨Elkies28.K28R031.datum104.prime⟩
noncomputable def split : SplitData 63691 where
  t0 := Elkies28.K28R031.datum104.translatedRoot
  t1 := Elkies28.K28R031.datum105.translatedRoot
  t2 := Elkies28.K28R031.datum106.translatedRoot
  exponent := Elkies28.K28R031.datum104.exponent
  root0 := Elkies28.K28R031.datum104.root
  root1 := Elkies28.K28R031.datum105.root
  root2 := Elkies28.K28R031.datum106.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134689)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6321, by decide⟩ ⟨6322, by decide⟩ ⟨6323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134689) = [(6321, 2), (6322, 2), (6323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum104 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum105 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum106 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum104 (mem031 Elkies28.K28R031.datum104 hm0) ⟨6321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum105 (mem031 Elkies28.K28R031.datum105 hm1) ⟨6322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum106 (mem031 Elkies28.K28R031.datum106 hm2) ⟨6323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134689

namespace Row134690
local instance : Fact (Nat.Prime 63719) := ⟨Elkies28.K28R031.datum109.prime⟩
noncomputable def split : SplitData 63719 where
  t0 := Elkies28.K28R031.datum109.translatedRoot
  t1 := Elkies28.K28R031.datum110.translatedRoot
  t2 := Elkies28.K28R031.datum111.translatedRoot
  exponent := Elkies28.K28R031.datum109.exponent
  root0 := Elkies28.K28R031.datum109.root
  root1 := Elkies28.K28R031.datum110.root
  root2 := Elkies28.K28R031.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134690)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6326, by decide⟩ ⟨6327, by decide⟩ ⟨6328, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134690) = [(6326, 2), (6327, 2), (6328, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum109 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum110 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum111 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum109 (mem031 Elkies28.K28R031.datum109 hm0) ⟨6326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum110 (mem031 Elkies28.K28R031.datum110 hm1) ⟨6327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum111 (mem031 Elkies28.K28R031.datum111 hm2) ⟨6328, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134690

namespace Row134691
local instance : Fact (Nat.Prime 63737) := ⟨Elkies28.K28R031.datum112.prime⟩
noncomputable def split : SplitData 63737 where
  t0 := Elkies28.K28R031.datum112.translatedRoot
  t1 := Elkies28.K28R031.datum113.translatedRoot
  t2 := Elkies28.K28R031.datum114.translatedRoot
  exponent := Elkies28.K28R031.datum112.exponent
  root0 := Elkies28.K28R031.datum112.root
  root1 := Elkies28.K28R031.datum113.root
  root2 := Elkies28.K28R031.datum114.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134691)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6329, by decide⟩ ⟨6330, by decide⟩ ⟨6331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134691) = [(6329, 2), (6330, 2), (6331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum112 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum113 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum114 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum112 (mem031 Elkies28.K28R031.datum112 hm0) ⟨6329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum113 (mem031 Elkies28.K28R031.datum113 hm1) ⟨6330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum114 (mem031 Elkies28.K28R031.datum114 hm2) ⟨6331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134691

namespace Row134692
local instance : Fact (Nat.Prime 63793) := ⟨Elkies28.K28R031.datum118.prime⟩
noncomputable def split : SplitData 63793 where
  t0 := Elkies28.K28R031.datum118.translatedRoot
  t1 := Elkies28.K28R031.datum119.translatedRoot
  t2 := Elkies28.K28R031.datum120.translatedRoot
  exponent := Elkies28.K28R031.datum118.exponent
  root0 := Elkies28.K28R031.datum118.root
  root1 := Elkies28.K28R031.datum119.root
  root2 := Elkies28.K28R031.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134692)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6335, by decide⟩ ⟨6336, by decide⟩ ⟨6337, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134692) = [(6335, 2), (6336, 2), (6337, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum118 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum119 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum120 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum118 (mem031 Elkies28.K28R031.datum118 hm0) ⟨6335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum119 (mem031 Elkies28.K28R031.datum119 hm1) ⟨6336, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum120 (mem031 Elkies28.K28R031.datum120 hm2) ⟨6337, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134692

namespace Row134693
local instance : Fact (Nat.Prime 63823) := ⟨Elkies28.K28R031.datum122.prime⟩
noncomputable def split : SplitData 63823 where
  t0 := Elkies28.K28R031.datum122.translatedRoot
  t1 := Elkies28.K28R031.datum123.translatedRoot
  t2 := Elkies28.K28R031.datum124.translatedRoot
  exponent := Elkies28.K28R031.datum122.exponent
  root0 := Elkies28.K28R031.datum122.root
  root1 := Elkies28.K28R031.datum123.root
  root2 := Elkies28.K28R031.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134693)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6339, by decide⟩ ⟨6340, by decide⟩ ⟨6341, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134693) = [(6339, 2), (6340, 2), (6341, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum122 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum123 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum124 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum122 (mem031 Elkies28.K28R031.datum122 hm0) ⟨6339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum123 (mem031 Elkies28.K28R031.datum123 hm1) ⟨6340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum124 (mem031 Elkies28.K28R031.datum124 hm2) ⟨6341, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134693

namespace Row134694
local instance : Fact (Nat.Prime 63857) := ⟨Elkies28.K28R031.datum127.prime⟩
noncomputable def split : SplitData 63857 where
  t0 := Elkies28.K28R031.datum127.translatedRoot
  t1 := Elkies28.K28R031.datum128.translatedRoot
  t2 := Elkies28.K28R031.datum129.translatedRoot
  exponent := Elkies28.K28R031.datum127.exponent
  root0 := Elkies28.K28R031.datum127.root
  root1 := Elkies28.K28R031.datum128.root
  root2 := Elkies28.K28R031.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134694)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6344, by decide⟩ ⟨6345, by decide⟩ ⟨6346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134694) = [(6344, 2), (6345, 2), (6346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum127 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum128 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum129 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum127 (mem031 Elkies28.K28R031.datum127 hm0) ⟨6344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum128 (mem031 Elkies28.K28R031.datum128 hm1) ⟨6345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum129 (mem031 Elkies28.K28R031.datum129 hm2) ⟨6346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134694

namespace Row134695
local instance : Fact (Nat.Prime 63863) := ⟨Elkies28.K28R031.datum130.prime⟩
noncomputable def split : SplitData 63863 where
  t0 := Elkies28.K28R031.datum130.translatedRoot
  t1 := Elkies28.K28R031.datum131.translatedRoot
  t2 := Elkies28.K28R031.datum132.translatedRoot
  exponent := Elkies28.K28R031.datum130.exponent
  root0 := Elkies28.K28R031.datum130.root
  root1 := Elkies28.K28R031.datum131.root
  root2 := Elkies28.K28R031.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134695)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6347, by decide⟩ ⟨6348, by decide⟩ ⟨6349, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134695) = [(6347, 2), (6348, 2), (6349, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum130 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum131 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum132 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum130 (mem031 Elkies28.K28R031.datum130 hm0) ⟨6347, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum131 (mem031 Elkies28.K28R031.datum131 hm1) ⟨6348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum132 (mem031 Elkies28.K28R031.datum132 hm2) ⟨6349, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134695

namespace Row134696
local instance : Fact (Nat.Prime 63901) := ⟨Elkies28.K28R031.datum133.prime⟩
noncomputable def split : SplitData 63901 where
  t0 := Elkies28.K28R031.datum133.translatedRoot
  t1 := Elkies28.K28R031.datum134.translatedRoot
  t2 := Elkies28.K28R031.datum135.translatedRoot
  exponent := Elkies28.K28R031.datum133.exponent
  root0 := Elkies28.K28R031.datum133.root
  root1 := Elkies28.K28R031.datum134.root
  root2 := Elkies28.K28R031.datum135.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134696)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6350, by decide⟩ ⟨6351, by decide⟩ ⟨6352, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134696) = [(6350, 2), (6351, 2), (6352, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum133 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum134 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum135 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum133 (mem031 Elkies28.K28R031.datum133 hm0) ⟨6350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum134 (mem031 Elkies28.K28R031.datum134 hm1) ⟨6351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum135 (mem031 Elkies28.K28R031.datum135 hm2) ⟨6352, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134696

namespace Row134697
local instance : Fact (Nat.Prime 63949) := ⟨Elkies28.K28R031.datum139.prime⟩
noncomputable def split : SplitData 63949 where
  t0 := Elkies28.K28R031.datum139.translatedRoot
  t1 := Elkies28.K28R031.datum140.translatedRoot
  t2 := Elkies28.K28R031.datum141.translatedRoot
  exponent := Elkies28.K28R031.datum139.exponent
  root0 := Elkies28.K28R031.datum139.root
  root1 := Elkies28.K28R031.datum140.root
  root2 := Elkies28.K28R031.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134697)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6356, by decide⟩ ⟨6357, by decide⟩ ⟨6358, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134697) = [(6356, 2), (6357, 2), (6358, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum139 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum140 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum141 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum139 (mem031 Elkies28.K28R031.datum139 hm0) ⟨6356, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum140 (mem031 Elkies28.K28R031.datum140 hm1) ⟨6357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum141 (mem031 Elkies28.K28R031.datum141 hm2) ⟨6358, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134697

namespace Row134698
local instance : Fact (Nat.Prime 64151) := ⟨Elkies28.K28R031.datum154.prime⟩
noncomputable def split : SplitData 64151 where
  t0 := Elkies28.K28R031.datum154.translatedRoot
  t1 := Elkies28.K28R031.datum155.translatedRoot
  t2 := Elkies28.K28R031.datum156.translatedRoot
  exponent := Elkies28.K28R031.datum154.exponent
  root0 := Elkies28.K28R031.datum154.root
  root1 := Elkies28.K28R031.datum155.root
  root2 := Elkies28.K28R031.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134698)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6371, by decide⟩ ⟨6372, by decide⟩ ⟨6373, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134698) = [(6371, 2), (6372, 2), (6373, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum154 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum155 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum156 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum154 (mem031 Elkies28.K28R031.datum154 hm0) ⟨6371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum155 (mem031 Elkies28.K28R031.datum155 hm1) ⟨6372, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum156 (mem031 Elkies28.K28R031.datum156 hm2) ⟨6373, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134698

namespace Row134699
local instance : Fact (Nat.Prime 64217) := ⟨Elkies28.K28R031.datum160.prime⟩
noncomputable def split : SplitData 64217 where
  t0 := Elkies28.K28R031.datum160.translatedRoot
  t1 := Elkies28.K28R031.datum161.translatedRoot
  t2 := Elkies28.K28R031.datum162.translatedRoot
  exponent := Elkies28.K28R031.datum160.exponent
  root0 := Elkies28.K28R031.datum160.root
  root1 := Elkies28.K28R031.datum161.root
  root2 := Elkies28.K28R031.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134699)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6377, by decide⟩ ⟨6378, by decide⟩ ⟨6379, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134699) = [(6377, 2), (6378, 2), (6379, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum160 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum161 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum162 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum160 (mem031 Elkies28.K28R031.datum160 hm0) ⟨6377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum161 (mem031 Elkies28.K28R031.datum161 hm1) ⟨6378, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum162 (mem031 Elkies28.K28R031.datum162 hm2) ⟨6379, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134699

namespace Row134700
local instance : Fact (Nat.Prime 64279) := ⟨Elkies28.K28R031.datum164.prime⟩
noncomputable def split : SplitData 64279 where
  t0 := Elkies28.K28R031.datum164.translatedRoot
  t1 := Elkies28.K28R031.datum165.translatedRoot
  t2 := Elkies28.K28R031.datum166.translatedRoot
  exponent := Elkies28.K28R031.datum164.exponent
  root0 := Elkies28.K28R031.datum164.root
  root1 := Elkies28.K28R031.datum165.root
  root2 := Elkies28.K28R031.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134700)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6381, by decide⟩ ⟨6382, by decide⟩ ⟨6383, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134700) = [(6381, 2), (6382, 2), (6383, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum164 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum165 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum166 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum164 (mem031 Elkies28.K28R031.datum164 hm0) ⟨6381, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum165 (mem031 Elkies28.K28R031.datum165 hm1) ⟨6382, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum166 (mem031 Elkies28.K28R031.datum166 hm2) ⟨6383, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134700

namespace Row134701
local instance : Fact (Nat.Prime 64303) := ⟨Elkies28.K28R031.datum168.prime⟩
noncomputable def split : SplitData 64303 where
  t0 := Elkies28.K28R031.datum168.translatedRoot
  t1 := Elkies28.K28R031.datum169.translatedRoot
  t2 := Elkies28.K28R031.datum170.translatedRoot
  exponent := Elkies28.K28R031.datum168.exponent
  root0 := Elkies28.K28R031.datum168.root
  root1 := Elkies28.K28R031.datum169.root
  root2 := Elkies28.K28R031.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134701)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6385, by decide⟩ ⟨6386, by decide⟩ ⟨6387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134701) = [(6385, 2), (6386, 2), (6387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum168 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum169 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum170 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum168 (mem031 Elkies28.K28R031.datum168 hm0) ⟨6385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum169 (mem031 Elkies28.K28R031.datum169 hm1) ⟨6386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum170 (mem031 Elkies28.K28R031.datum170 hm2) ⟨6387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134701

namespace Row134702
local instance : Fact (Nat.Prime 64333) := ⟨Elkies28.K28R031.datum173.prime⟩
noncomputable def split : SplitData 64333 where
  t0 := Elkies28.K28R031.datum173.translatedRoot
  t1 := Elkies28.K28R031.datum174.translatedRoot
  t2 := Elkies28.K28R031.datum175.translatedRoot
  exponent := Elkies28.K28R031.datum173.exponent
  root0 := Elkies28.K28R031.datum173.root
  root1 := Elkies28.K28R031.datum174.root
  root2 := Elkies28.K28R031.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134702)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6390, by decide⟩ ⟨6391, by decide⟩ ⟨6392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134702) = [(6390, 2), (6391, 2), (6392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum173 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum174 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum175 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum173 (mem031 Elkies28.K28R031.datum173 hm0) ⟨6390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum174 (mem031 Elkies28.K28R031.datum174 hm1) ⟨6391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum175 (mem031 Elkies28.K28R031.datum175 hm2) ⟨6392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134702

namespace Row134703
local instance : Fact (Nat.Prime 64373) := ⟨Elkies28.K28R031.datum176.prime⟩
noncomputable def split : SplitData 64373 where
  t0 := Elkies28.K28R031.datum176.translatedRoot
  t1 := Elkies28.K28R031.datum177.translatedRoot
  t2 := Elkies28.K28R031.datum178.translatedRoot
  exponent := Elkies28.K28R031.datum176.exponent
  root0 := Elkies28.K28R031.datum176.root
  root1 := Elkies28.K28R031.datum177.root
  root2 := Elkies28.K28R031.datum178.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134703)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6393, by decide⟩ ⟨6394, by decide⟩ ⟨6395, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134703) = [(6393, 2), (6394, 2), (6395, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum176 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum177 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum178 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum176 (mem031 Elkies28.K28R031.datum176 hm0) ⟨6393, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum177 (mem031 Elkies28.K28R031.datum177 hm1) ⟨6394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum178 (mem031 Elkies28.K28R031.datum178 hm2) ⟨6395, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134703

namespace Row134704
local instance : Fact (Nat.Prime 64433) := ⟨Elkies28.K28R031.datum182.prime⟩
noncomputable def split : SplitData 64433 where
  t0 := Elkies28.K28R031.datum182.translatedRoot
  t1 := Elkies28.K28R031.datum183.translatedRoot
  t2 := Elkies28.K28R031.datum184.translatedRoot
  exponent := Elkies28.K28R031.datum182.exponent
  root0 := Elkies28.K28R031.datum182.root
  root1 := Elkies28.K28R031.datum183.root
  root2 := Elkies28.K28R031.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134704)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6399, by decide⟩ ⟨6400, by decide⟩ ⟨6401, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134704) = [(6399, 2), (6400, 2), (6401, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum182 ∈ Elkies28.K28C031.rawData := by simp [Elkies28.K28C031.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum183 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum184 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum182 (mem031 Elkies28.K28R031.datum182 hm0) ⟨6399, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum183 (mem032 Elkies28.K28R031.datum183 hm1) ⟨6400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum184 (mem032 Elkies28.K28R031.datum184 hm2) ⟨6401, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134704

namespace Row134705
local instance : Fact (Nat.Prime 64439) := ⟨Elkies28.K28R031.datum185.prime⟩
noncomputable def split : SplitData 64439 where
  t0 := Elkies28.K28R031.datum185.translatedRoot
  t1 := Elkies28.K28R031.datum186.translatedRoot
  t2 := Elkies28.K28R031.datum187.translatedRoot
  exponent := Elkies28.K28R031.datum185.exponent
  root0 := Elkies28.K28R031.datum185.root
  root1 := Elkies28.K28R031.datum186.root
  root2 := Elkies28.K28R031.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134705)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6402, by decide⟩ ⟨6403, by decide⟩ ⟨6404, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134705) = [(6402, 2), (6403, 2), (6404, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum185 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum186 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum187 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum185 (mem032 Elkies28.K28R031.datum185 hm0) ⟨6402, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum186 (mem032 Elkies28.K28R031.datum186 hm1) ⟨6403, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum187 (mem032 Elkies28.K28R031.datum187 hm2) ⟨6404, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134705

namespace Row134706
local instance : Fact (Nat.Prime 64483) := ⟨Elkies28.K28R031.datum190.prime⟩
noncomputable def split : SplitData 64483 where
  t0 := Elkies28.K28R031.datum190.translatedRoot
  t1 := Elkies28.K28R031.datum191.translatedRoot
  t2 := Elkies28.K28R031.datum192.translatedRoot
  exponent := Elkies28.K28R031.datum190.exponent
  root0 := Elkies28.K28R031.datum190.root
  root1 := Elkies28.K28R031.datum191.root
  root2 := Elkies28.K28R031.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134706)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6407, by decide⟩ ⟨6408, by decide⟩ ⟨6409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134706) = [(6407, 2), (6408, 2), (6409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum190 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum191 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R031.datum192 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R031.datum190 (mem032 Elkies28.K28R031.datum190 hm0) ⟨6407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum191 (mem032 Elkies28.K28R031.datum191 hm1) ⟨6408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R031.datum192 (mem032 Elkies28.K28R031.datum192 hm2) ⟨6409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134706

namespace Row134707
local instance : Fact (Nat.Prime 64613) := ⟨Elkies28.K28R032.datum000.prime⟩
noncomputable def split : SplitData 64613 where
  t0 := Elkies28.K28R032.datum000.translatedRoot
  t1 := Elkies28.K28R032.datum001.translatedRoot
  t2 := Elkies28.K28R032.datum002.translatedRoot
  exponent := Elkies28.K28R032.datum000.exponent
  root0 := Elkies28.K28R032.datum000.root
  root1 := Elkies28.K28R032.datum001.root
  root2 := Elkies28.K28R032.datum002.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134707)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6417, by decide⟩ ⟨6418, by decide⟩ ⟨6419, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134707) = [(6417, 2), (6418, 2), (6419, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum000 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum001 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum002 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum000 (mem032 Elkies28.K28R032.datum000 hm0) ⟨6417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum001 (mem032 Elkies28.K28R032.datum001 hm1) ⟨6418, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum002 (mem032 Elkies28.K28R032.datum002 hm2) ⟨6419, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134707

namespace Row134708
local instance : Fact (Nat.Prime 64621) := ⟨Elkies28.K28R032.datum003.prime⟩
noncomputable def split : SplitData 64621 where
  t0 := Elkies28.K28R032.datum003.translatedRoot
  t1 := Elkies28.K28R032.datum004.translatedRoot
  t2 := Elkies28.K28R032.datum005.translatedRoot
  exponent := Elkies28.K28R032.datum003.exponent
  root0 := Elkies28.K28R032.datum003.root
  root1 := Elkies28.K28R032.datum004.root
  root2 := Elkies28.K28R032.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134708)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6420, by decide⟩ ⟨6421, by decide⟩ ⟨6422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134708) = [(6420, 2), (6421, 2), (6422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum003 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum004 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum005 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum003 (mem032 Elkies28.K28R032.datum003 hm0) ⟨6420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum004 (mem032 Elkies28.K28R032.datum004 hm1) ⟨6421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum005 (mem032 Elkies28.K28R032.datum005 hm2) ⟨6422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134708

namespace Row134709
local instance : Fact (Nat.Prime 64627) := ⟨Elkies28.K28R032.datum006.prime⟩
noncomputable def split : SplitData 64627 where
  t0 := Elkies28.K28R032.datum006.translatedRoot
  t1 := Elkies28.K28R032.datum007.translatedRoot
  t2 := Elkies28.K28R032.datum008.translatedRoot
  exponent := Elkies28.K28R032.datum006.exponent
  root0 := Elkies28.K28R032.datum006.root
  root1 := Elkies28.K28R032.datum007.root
  root2 := Elkies28.K28R032.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134709)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6423, by decide⟩ ⟨6424, by decide⟩ ⟨6425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134709) = [(6423, 2), (6424, 2), (6425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum006 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum007 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum008 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum006 (mem032 Elkies28.K28R032.datum006 hm0) ⟨6423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum007 (mem032 Elkies28.K28R032.datum007 hm1) ⟨6424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum008 (mem032 Elkies28.K28R032.datum008 hm2) ⟨6425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134709

namespace Row134710
local instance : Fact (Nat.Prime 64633) := ⟨Elkies28.K28R032.datum009.prime⟩
noncomputable def split : SplitData 64633 where
  t0 := Elkies28.K28R032.datum009.translatedRoot
  t1 := Elkies28.K28R032.datum010.translatedRoot
  t2 := Elkies28.K28R032.datum011.translatedRoot
  exponent := Elkies28.K28R032.datum009.exponent
  root0 := Elkies28.K28R032.datum009.root
  root1 := Elkies28.K28R032.datum010.root
  root2 := Elkies28.K28R032.datum011.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134710)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6426, by decide⟩ ⟨6427, by decide⟩ ⟨6428, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134710) = [(6426, 2), (6427, 2), (6428, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum009 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum010 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum011 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum009 (mem032 Elkies28.K28R032.datum009 hm0) ⟨6426, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum010 (mem032 Elkies28.K28R032.datum010 hm1) ⟨6427, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum011 (mem032 Elkies28.K28R032.datum011 hm2) ⟨6428, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134710

namespace Row134711
local instance : Fact (Nat.Prime 64709) := ⟨Elkies28.K28R032.datum015.prime⟩
noncomputable def split : SplitData 64709 where
  t0 := Elkies28.K28R032.datum015.translatedRoot
  t1 := Elkies28.K28R032.datum016.translatedRoot
  t2 := Elkies28.K28R032.datum017.translatedRoot
  exponent := Elkies28.K28R032.datum015.exponent
  root0 := Elkies28.K28R032.datum015.root
  root1 := Elkies28.K28R032.datum016.root
  root2 := Elkies28.K28R032.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134711)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6432, by decide⟩ ⟨6433, by decide⟩ ⟨6434, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134711) = [(6432, 2), (6433, 2), (6434, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum015 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum016 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum017 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum015 (mem032 Elkies28.K28R032.datum015 hm0) ⟨6432, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum016 (mem032 Elkies28.K28R032.datum016 hm1) ⟨6433, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum017 (mem032 Elkies28.K28R032.datum017 hm2) ⟨6434, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134711

namespace Row134712
local instance : Fact (Nat.Prime 64717) := ⟨Elkies28.K28R032.datum018.prime⟩
noncomputable def split : SplitData 64717 where
  t0 := Elkies28.K28R032.datum018.translatedRoot
  t1 := Elkies28.K28R032.datum019.translatedRoot
  t2 := Elkies28.K28R032.datum020.translatedRoot
  exponent := Elkies28.K28R032.datum018.exponent
  root0 := Elkies28.K28R032.datum018.root
  root1 := Elkies28.K28R032.datum019.root
  root2 := Elkies28.K28R032.datum020.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134712)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6435, by decide⟩ ⟨6436, by decide⟩ ⟨6437, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134712) = [(6435, 2), (6436, 2), (6437, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum018 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum019 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum020 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum018 (mem032 Elkies28.K28R032.datum018 hm0) ⟨6435, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum019 (mem032 Elkies28.K28R032.datum019 hm1) ⟨6436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum020 (mem032 Elkies28.K28R032.datum020 hm2) ⟨6437, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134712

namespace Row134713
local instance : Fact (Nat.Prime 64877) := ⟨Elkies28.K28R032.datum026.prime⟩
noncomputable def split : SplitData 64877 where
  t0 := Elkies28.K28R032.datum026.translatedRoot
  t1 := Elkies28.K28R032.datum027.translatedRoot
  t2 := Elkies28.K28R032.datum028.translatedRoot
  exponent := Elkies28.K28R032.datum026.exponent
  root0 := Elkies28.K28R032.datum026.root
  root1 := Elkies28.K28R032.datum027.root
  root2 := Elkies28.K28R032.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134713)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6443, by decide⟩ ⟨6444, by decide⟩ ⟨6445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134713) = [(6443, 2), (6444, 2), (6445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum026 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum027 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum028 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum026 (mem032 Elkies28.K28R032.datum026 hm0) ⟨6443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum027 (mem032 Elkies28.K28R032.datum027 hm1) ⟨6444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum028 (mem032 Elkies28.K28R032.datum028 hm2) ⟨6445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134713

namespace Row134714
local instance : Fact (Nat.Prime 64879) := ⟨Elkies28.K28R032.datum029.prime⟩
noncomputable def split : SplitData 64879 where
  t0 := Elkies28.K28R032.datum029.translatedRoot
  t1 := Elkies28.K28R032.datum030.translatedRoot
  t2 := Elkies28.K28R032.datum031.translatedRoot
  exponent := Elkies28.K28R032.datum029.exponent
  root0 := Elkies28.K28R032.datum029.root
  root1 := Elkies28.K28R032.datum030.root
  root2 := Elkies28.K28R032.datum031.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134714)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6446, by decide⟩ ⟨6447, by decide⟩ ⟨6448, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134714) = [(6446, 2), (6447, 2), (6448, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum029 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum030 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum031 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum029 (mem032 Elkies28.K28R032.datum029 hm0) ⟨6446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum030 (mem032 Elkies28.K28R032.datum030 hm1) ⟨6447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum031 (mem032 Elkies28.K28R032.datum031 hm2) ⟨6448, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134714

namespace Row134715
local instance : Fact (Nat.Prime 64921) := ⟨Elkies28.K28R032.datum034.prime⟩
noncomputable def split : SplitData 64921 where
  t0 := Elkies28.K28R032.datum034.translatedRoot
  t1 := Elkies28.K28R032.datum035.translatedRoot
  t2 := Elkies28.K28R032.datum036.translatedRoot
  exponent := Elkies28.K28R032.datum034.exponent
  root0 := Elkies28.K28R032.datum034.root
  root1 := Elkies28.K28R032.datum035.root
  root2 := Elkies28.K28R032.datum036.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134715)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6451, by decide⟩ ⟨6452, by decide⟩ ⟨6453, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134715) = [(6451, 2), (6452, 2), (6453, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum034 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum035 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum036 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum034 (mem032 Elkies28.K28R032.datum034 hm0) ⟨6451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum035 (mem032 Elkies28.K28R032.datum035 hm1) ⟨6452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum036 (mem032 Elkies28.K28R032.datum036 hm2) ⟨6453, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134715

namespace Row134716
local instance : Fact (Nat.Prime 64997) := ⟨Elkies28.K28R032.datum038.prime⟩
noncomputable def split : SplitData 64997 where
  t0 := Elkies28.K28R032.datum038.translatedRoot
  t1 := Elkies28.K28R032.datum039.translatedRoot
  t2 := Elkies28.K28R032.datum040.translatedRoot
  exponent := Elkies28.K28R032.datum038.exponent
  root0 := Elkies28.K28R032.datum038.root
  root1 := Elkies28.K28R032.datum039.root
  root2 := Elkies28.K28R032.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134716)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6455, by decide⟩ ⟨6456, by decide⟩ ⟨6457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134716) = [(6455, 2), (6456, 2), (6457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum038 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum039 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum040 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum038 (mem032 Elkies28.K28R032.datum038 hm0) ⟨6455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum039 (mem032 Elkies28.K28R032.datum039 hm1) ⟨6456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum040 (mem032 Elkies28.K28R032.datum040 hm2) ⟨6457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134716

namespace Row134717
local instance : Fact (Nat.Prime 65123) := ⟨Elkies28.K28R032.datum048.prime⟩
noncomputable def split : SplitData 65123 where
  t0 := Elkies28.K28R032.datum048.translatedRoot
  t1 := Elkies28.K28R032.datum049.translatedRoot
  t2 := Elkies28.K28R032.datum050.translatedRoot
  exponent := Elkies28.K28R032.datum048.exponent
  root0 := Elkies28.K28R032.datum048.root
  root1 := Elkies28.K28R032.datum049.root
  root2 := Elkies28.K28R032.datum050.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134717)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6465, by decide⟩ ⟨6466, by decide⟩ ⟨6467, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134717) = [(6465, 2), (6466, 2), (6467, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum048 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum049 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum050 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum048 (mem032 Elkies28.K28R032.datum048 hm0) ⟨6465, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum049 (mem032 Elkies28.K28R032.datum049 hm1) ⟨6466, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum050 (mem032 Elkies28.K28R032.datum050 hm2) ⟨6467, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134717

namespace Row134718
local instance : Fact (Nat.Prime 65141) := ⟨Elkies28.K28R032.datum052.prime⟩
noncomputable def split : SplitData 65141 where
  t0 := Elkies28.K28R032.datum052.translatedRoot
  t1 := Elkies28.K28R032.datum053.translatedRoot
  t2 := Elkies28.K28R032.datum054.translatedRoot
  exponent := Elkies28.K28R032.datum052.exponent
  root0 := Elkies28.K28R032.datum052.root
  root1 := Elkies28.K28R032.datum053.root
  root2 := Elkies28.K28R032.datum054.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134718)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6469, by decide⟩ ⟨6470, by decide⟩ ⟨6471, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134718) = [(6469, 2), (6470, 2), (6471, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum052 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum053 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum054 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum052 (mem032 Elkies28.K28R032.datum052 hm0) ⟨6469, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum053 (mem032 Elkies28.K28R032.datum053 hm1) ⟨6470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum054 (mem032 Elkies28.K28R032.datum054 hm2) ⟨6471, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134718

namespace Row134719
local instance : Fact (Nat.Prime 65183) := ⟨Elkies28.K28R032.datum060.prime⟩
noncomputable def split : SplitData 65183 where
  t0 := Elkies28.K28R032.datum060.translatedRoot
  t1 := Elkies28.K28R032.datum061.translatedRoot
  t2 := Elkies28.K28R032.datum062.translatedRoot
  exponent := Elkies28.K28R032.datum060.exponent
  root0 := Elkies28.K28R032.datum060.root
  root1 := Elkies28.K28R032.datum061.root
  root2 := Elkies28.K28R032.datum062.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134719)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6477, by decide⟩ ⟨6478, by decide⟩ ⟨6479, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134719) = [(6477, 2), (6478, 2), (6479, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum060 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum061 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum062 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum060 (mem032 Elkies28.K28R032.datum060 hm0) ⟨6477, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum061 (mem032 Elkies28.K28R032.datum061 hm1) ⟨6478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum062 (mem032 Elkies28.K28R032.datum062 hm2) ⟨6479, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134719

namespace Row134720
local instance : Fact (Nat.Prime 65267) := ⟨Elkies28.K28R032.datum065.prime⟩
noncomputable def split : SplitData 65267 where
  t0 := Elkies28.K28R032.datum065.translatedRoot
  t1 := Elkies28.K28R032.datum066.translatedRoot
  t2 := Elkies28.K28R032.datum067.translatedRoot
  exponent := Elkies28.K28R032.datum065.exponent
  root0 := Elkies28.K28R032.datum065.root
  root1 := Elkies28.K28R032.datum066.root
  root2 := Elkies28.K28R032.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134720)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6482, by decide⟩ ⟨6483, by decide⟩ ⟨6484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134720) = [(6482, 2), (6483, 2), (6484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum065 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum066 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum067 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum065 (mem032 Elkies28.K28R032.datum065 hm0) ⟨6482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum066 (mem032 Elkies28.K28R032.datum066 hm1) ⟨6483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum067 (mem032 Elkies28.K28R032.datum067 hm2) ⟨6484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134720

namespace Row134721
local instance : Fact (Nat.Prime 65521) := ⟨Elkies28.K28R032.datum080.prime⟩
noncomputable def split : SplitData 65521 where
  t0 := Elkies28.K28R032.datum080.translatedRoot
  t1 := Elkies28.K28R032.datum081.translatedRoot
  t2 := Elkies28.K28R032.datum082.translatedRoot
  exponent := Elkies28.K28R032.datum080.exponent
  root0 := Elkies28.K28R032.datum080.root
  root1 := Elkies28.K28R032.datum081.root
  root2 := Elkies28.K28R032.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134721)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6497, by decide⟩ ⟨6498, by decide⟩ ⟨6499, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134721) = [(6497, 2), (6498, 2), (6499, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum080 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum081 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum082 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum080 (mem032 Elkies28.K28R032.datum080 hm0) ⟨6497, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum081 (mem032 Elkies28.K28R032.datum081 hm1) ⟨6498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum082 (mem032 Elkies28.K28R032.datum082 hm2) ⟨6499, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134721

namespace Row134722
local instance : Fact (Nat.Prime 65563) := ⟨Elkies28.K28R032.datum085.prime⟩
noncomputable def split : SplitData 65563 where
  t0 := Elkies28.K28R032.datum085.translatedRoot
  t1 := Elkies28.K28R032.datum086.translatedRoot
  t2 := Elkies28.K28R032.datum087.translatedRoot
  exponent := Elkies28.K28R032.datum085.exponent
  root0 := Elkies28.K28R032.datum085.root
  root1 := Elkies28.K28R032.datum086.root
  root2 := Elkies28.K28R032.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134722)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6502, by decide⟩ ⟨6503, by decide⟩ ⟨6504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134722) = [(6502, 2), (6503, 2), (6504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum085 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum086 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum087 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum085 (mem032 Elkies28.K28R032.datum085 hm0) ⟨6502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum086 (mem032 Elkies28.K28R032.datum086 hm1) ⟨6503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum087 (mem032 Elkies28.K28R032.datum087 hm2) ⟨6504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134722

namespace Row134723
local instance : Fact (Nat.Prime 65579) := ⟨Elkies28.K28R032.datum088.prime⟩
noncomputable def split : SplitData 65579 where
  t0 := Elkies28.K28R032.datum088.translatedRoot
  t1 := Elkies28.K28R032.datum089.translatedRoot
  t2 := Elkies28.K28R032.datum090.translatedRoot
  exponent := Elkies28.K28R032.datum088.exponent
  root0 := Elkies28.K28R032.datum088.root
  root1 := Elkies28.K28R032.datum089.root
  root2 := Elkies28.K28R032.datum090.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134723)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6505, by decide⟩ ⟨6506, by decide⟩ ⟨6507, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134723) = [(6505, 2), (6506, 2), (6507, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum088 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum089 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum090 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum088 (mem032 Elkies28.K28R032.datum088 hm0) ⟨6505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum089 (mem032 Elkies28.K28R032.datum089 hm1) ⟨6506, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum090 (mem032 Elkies28.K28R032.datum090 hm2) ⟨6507, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134723

namespace Row134724
local instance : Fact (Nat.Prime 65587) := ⟨Elkies28.K28R032.datum091.prime⟩
noncomputable def split : SplitData 65587 where
  t0 := Elkies28.K28R032.datum091.translatedRoot
  t1 := Elkies28.K28R032.datum092.translatedRoot
  t2 := Elkies28.K28R032.datum093.translatedRoot
  exponent := Elkies28.K28R032.datum091.exponent
  root0 := Elkies28.K28R032.datum091.root
  root1 := Elkies28.K28R032.datum092.root
  root2 := Elkies28.K28R032.datum093.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134724)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6508, by decide⟩ ⟨6509, by decide⟩ ⟨6510, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134724) = [(6508, 2), (6509, 2), (6510, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum091 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum092 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum093 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum091 (mem032 Elkies28.K28R032.datum091 hm0) ⟨6508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum092 (mem032 Elkies28.K28R032.datum092 hm1) ⟨6509, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum093 (mem032 Elkies28.K28R032.datum093 hm2) ⟨6510, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134724

namespace Row134725
local instance : Fact (Nat.Prime 65699) := ⟨Elkies28.K28R032.datum101.prime⟩
noncomputable def split : SplitData 65699 where
  t0 := Elkies28.K28R032.datum101.translatedRoot
  t1 := Elkies28.K28R032.datum102.translatedRoot
  t2 := Elkies28.K28R032.datum103.translatedRoot
  exponent := Elkies28.K28R032.datum101.exponent
  root0 := Elkies28.K28R032.datum101.root
  root1 := Elkies28.K28R032.datum102.root
  root2 := Elkies28.K28R032.datum103.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134725)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6518, by decide⟩ ⟨6519, by decide⟩ ⟨6520, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134725) = [(6518, 2), (6519, 2), (6520, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum101 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum102 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum103 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum101 (mem032 Elkies28.K28R032.datum101 hm0) ⟨6518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum102 (mem032 Elkies28.K28R032.datum102 hm1) ⟨6519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum103 (mem032 Elkies28.K28R032.datum103 hm2) ⟨6520, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134725

namespace Row134726
local instance : Fact (Nat.Prime 65927) := ⟨Elkies28.K28R032.datum116.prime⟩
noncomputable def split : SplitData 65927 where
  t0 := Elkies28.K28R032.datum116.translatedRoot
  t1 := Elkies28.K28R032.datum117.translatedRoot
  t2 := Elkies28.K28R032.datum118.translatedRoot
  exponent := Elkies28.K28R032.datum116.exponent
  root0 := Elkies28.K28R032.datum116.root
  root1 := Elkies28.K28R032.datum117.root
  root2 := Elkies28.K28R032.datum118.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134726)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6533, by decide⟩ ⟨6534, by decide⟩ ⟨6535, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134726) = [(6533, 2), (6534, 2), (6535, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum116 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum117 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum118 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum116 (mem032 Elkies28.K28R032.datum116 hm0) ⟨6533, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum117 (mem032 Elkies28.K28R032.datum117 hm1) ⟨6534, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum118 (mem032 Elkies28.K28R032.datum118 hm2) ⟨6535, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134726

namespace Row134727
local instance : Fact (Nat.Prime 66089) := ⟨Elkies28.K28R032.datum130.prime⟩
noncomputable def split : SplitData 66089 where
  t0 := Elkies28.K28R032.datum130.translatedRoot
  t1 := Elkies28.K28R032.datum131.translatedRoot
  t2 := Elkies28.K28R032.datum132.translatedRoot
  exponent := Elkies28.K28R032.datum130.exponent
  root0 := Elkies28.K28R032.datum130.root
  root1 := Elkies28.K28R032.datum131.root
  root2 := Elkies28.K28R032.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134727)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6547, by decide⟩ ⟨6548, by decide⟩ ⟨6549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134727) = [(6547, 2), (6548, 2), (6549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum130 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum131 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum132 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum130 (mem032 Elkies28.K28R032.datum130 hm0) ⟨6547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum131 (mem032 Elkies28.K28R032.datum131 hm1) ⟨6548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum132 (mem032 Elkies28.K28R032.datum132 hm2) ⟨6549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134727

namespace Row134728
local instance : Fact (Nat.Prime 66107) := ⟨Elkies28.K28R032.datum134.prime⟩
noncomputable def split : SplitData 66107 where
  t0 := Elkies28.K28R032.datum134.translatedRoot
  t1 := Elkies28.K28R032.datum135.translatedRoot
  t2 := Elkies28.K28R032.datum136.translatedRoot
  exponent := Elkies28.K28R032.datum134.exponent
  root0 := Elkies28.K28R032.datum134.root
  root1 := Elkies28.K28R032.datum135.root
  root2 := Elkies28.K28R032.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134728)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6551, by decide⟩ ⟨6552, by decide⟩ ⟨6553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134728) = [(6551, 2), (6552, 2), (6553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum134 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum135 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum136 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum134 (mem032 Elkies28.K28R032.datum134 hm0) ⟨6551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum135 (mem032 Elkies28.K28R032.datum135 hm1) ⟨6552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum136 (mem032 Elkies28.K28R032.datum136 hm2) ⟨6553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134728

namespace Row134729
local instance : Fact (Nat.Prime 66173) := ⟨Elkies28.K28R032.datum139.prime⟩
noncomputable def split : SplitData 66173 where
  t0 := Elkies28.K28R032.datum139.translatedRoot
  t1 := Elkies28.K28R032.datum140.translatedRoot
  t2 := Elkies28.K28R032.datum141.translatedRoot
  exponent := Elkies28.K28R032.datum139.exponent
  root0 := Elkies28.K28R032.datum139.root
  root1 := Elkies28.K28R032.datum140.root
  root2 := Elkies28.K28R032.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134729)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6556, by decide⟩ ⟨6557, by decide⟩ ⟨6558, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134729) = [(6556, 2), (6557, 2), (6558, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum139 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum140 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum141 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum139 (mem032 Elkies28.K28R032.datum139 hm0) ⟨6556, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum140 (mem032 Elkies28.K28R032.datum140 hm1) ⟨6557, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum141 (mem032 Elkies28.K28R032.datum141 hm2) ⟨6558, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134729

namespace Row134730
local instance : Fact (Nat.Prime 66191) := ⟨Elkies28.K28R032.datum142.prime⟩
noncomputable def split : SplitData 66191 where
  t0 := Elkies28.K28R032.datum142.translatedRoot
  t1 := Elkies28.K28R032.datum143.translatedRoot
  t2 := Elkies28.K28R032.datum144.translatedRoot
  exponent := Elkies28.K28R032.datum142.exponent
  root0 := Elkies28.K28R032.datum142.root
  root1 := Elkies28.K28R032.datum143.root
  root2 := Elkies28.K28R032.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134730)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6559, by decide⟩ ⟨6560, by decide⟩ ⟨6561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134730) = [(6559, 2), (6560, 2), (6561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum142 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum143 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum144 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum142 (mem032 Elkies28.K28R032.datum142 hm0) ⟨6559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum143 (mem032 Elkies28.K28R032.datum143 hm1) ⟨6560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum144 (mem032 Elkies28.K28R032.datum144 hm2) ⟨6561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134730

namespace Row134731
local instance : Fact (Nat.Prime 66301) := ⟨Elkies28.K28R032.datum147.prime⟩
noncomputable def split : SplitData 66301 where
  t0 := Elkies28.K28R032.datum147.translatedRoot
  t1 := Elkies28.K28R032.datum148.translatedRoot
  t2 := Elkies28.K28R032.datum149.translatedRoot
  exponent := Elkies28.K28R032.datum147.exponent
  root0 := Elkies28.K28R032.datum147.root
  root1 := Elkies28.K28R032.datum148.root
  root2 := Elkies28.K28R032.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134731)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6564, by decide⟩ ⟨6565, by decide⟩ ⟨6566, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134731) = [(6564, 2), (6565, 2), (6566, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum147 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum148 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum149 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum147 (mem032 Elkies28.K28R032.datum147 hm0) ⟨6564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum148 (mem032 Elkies28.K28R032.datum148 hm1) ⟨6565, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum149 (mem032 Elkies28.K28R032.datum149 hm2) ⟨6566, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134731

namespace Row134732
local instance : Fact (Nat.Prime 66343) := ⟨Elkies28.K28R032.datum150.prime⟩
noncomputable def split : SplitData 66343 where
  t0 := Elkies28.K28R032.datum150.translatedRoot
  t1 := Elkies28.K28R032.datum151.translatedRoot
  t2 := Elkies28.K28R032.datum152.translatedRoot
  exponent := Elkies28.K28R032.datum150.exponent
  root0 := Elkies28.K28R032.datum150.root
  root1 := Elkies28.K28R032.datum151.root
  root2 := Elkies28.K28R032.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134732)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6567, by decide⟩ ⟨6568, by decide⟩ ⟨6569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134732) = [(6567, 2), (6568, 2), (6569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum150 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum151 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum152 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum150 (mem032 Elkies28.K28R032.datum150 hm0) ⟨6567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum151 (mem032 Elkies28.K28R032.datum151 hm1) ⟨6568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum152 (mem032 Elkies28.K28R032.datum152 hm2) ⟨6569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134732

namespace Row134733
local instance : Fact (Nat.Prime 66347) := ⟨Elkies28.K28R032.datum153.prime⟩
noncomputable def split : SplitData 66347 where
  t0 := Elkies28.K28R032.datum153.translatedRoot
  t1 := Elkies28.K28R032.datum154.translatedRoot
  t2 := Elkies28.K28R032.datum155.translatedRoot
  exponent := Elkies28.K28R032.datum153.exponent
  root0 := Elkies28.K28R032.datum153.root
  root1 := Elkies28.K28R032.datum154.root
  root2 := Elkies28.K28R032.datum155.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134733)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6570, by decide⟩ ⟨6571, by decide⟩ ⟨6572, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134733) = [(6570, 2), (6571, 2), (6572, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum153 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum154 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum155 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum153 (mem032 Elkies28.K28R032.datum153 hm0) ⟨6570, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum154 (mem032 Elkies28.K28R032.datum154 hm1) ⟨6571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum155 (mem032 Elkies28.K28R032.datum155 hm2) ⟨6572, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134733

namespace Row134734
local instance : Fact (Nat.Prime 66431) := ⟨Elkies28.K28R032.datum159.prime⟩
noncomputable def split : SplitData 66431 where
  t0 := Elkies28.K28R032.datum159.translatedRoot
  t1 := Elkies28.K28R032.datum160.translatedRoot
  t2 := Elkies28.K28R032.datum161.translatedRoot
  exponent := Elkies28.K28R032.datum159.exponent
  root0 := Elkies28.K28R032.datum159.root
  root1 := Elkies28.K28R032.datum160.root
  root2 := Elkies28.K28R032.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134734)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6576, by decide⟩ ⟨6577, by decide⟩ ⟨6578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134734) = [(6576, 2), (6577, 2), (6578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum159 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum160 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum161 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum159 (mem032 Elkies28.K28R032.datum159 hm0) ⟨6576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum160 (mem032 Elkies28.K28R032.datum160 hm1) ⟨6577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum161 (mem032 Elkies28.K28R032.datum161 hm2) ⟨6578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134734

namespace Row134735
local instance : Fact (Nat.Prime 66541) := ⟨Elkies28.K28R032.datum167.prime⟩
noncomputable def split : SplitData 66541 where
  t0 := Elkies28.K28R032.datum167.translatedRoot
  t1 := Elkies28.K28R032.datum168.translatedRoot
  t2 := Elkies28.K28R032.datum169.translatedRoot
  exponent := Elkies28.K28R032.datum167.exponent
  root0 := Elkies28.K28R032.datum167.root
  root1 := Elkies28.K28R032.datum168.root
  root2 := Elkies28.K28R032.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134735)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6584, by decide⟩ ⟨6585, by decide⟩ ⟨6586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134735) = [(6584, 2), (6585, 2), (6586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum167 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum168 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum169 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum167 (mem032 Elkies28.K28R032.datum167 hm0) ⟨6584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum168 (mem032 Elkies28.K28R032.datum168 hm1) ⟨6585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum169 (mem032 Elkies28.K28R032.datum169 hm2) ⟨6586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134735

namespace Row134736
local instance : Fact (Nat.Prime 66587) := ⟨Elkies28.K28R032.datum173.prime⟩
noncomputable def split : SplitData 66587 where
  t0 := Elkies28.K28R032.datum173.translatedRoot
  t1 := Elkies28.K28R032.datum174.translatedRoot
  t2 := Elkies28.K28R032.datum175.translatedRoot
  exponent := Elkies28.K28R032.datum173.exponent
  root0 := Elkies28.K28R032.datum173.root
  root1 := Elkies28.K28R032.datum174.root
  root2 := Elkies28.K28R032.datum175.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134736)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6590, by decide⟩ ⟨6591, by decide⟩ ⟨6592, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134736) = [(6590, 2), (6591, 2), (6592, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum173 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum174 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum175 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum173 (mem032 Elkies28.K28R032.datum173 hm0) ⟨6590, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum174 (mem032 Elkies28.K28R032.datum174 hm1) ⟨6591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum175 (mem032 Elkies28.K28R032.datum175 hm2) ⟨6592, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134736

namespace Row134737
local instance : Fact (Nat.Prime 66739) := ⟨Elkies28.K28R032.datum182.prime⟩
noncomputable def split : SplitData 66739 where
  t0 := Elkies28.K28R032.datum182.translatedRoot
  t1 := Elkies28.K28R032.datum183.translatedRoot
  t2 := Elkies28.K28R032.datum184.translatedRoot
  exponent := Elkies28.K28R032.datum182.exponent
  root0 := Elkies28.K28R032.datum182.root
  root1 := Elkies28.K28R032.datum183.root
  root2 := Elkies28.K28R032.datum184.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134737)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6599, by decide⟩ ⟨6600, by decide⟩ ⟨6601, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134737) = [(6599, 2), (6600, 2), (6601, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum182 ∈ Elkies28.K28C032.rawData := by simp [Elkies28.K28C032.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum183 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum184 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum182 (mem032 Elkies28.K28R032.datum182 hm0) ⟨6599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum183 (mem033 Elkies28.K28R032.datum183 hm1) ⟨6600, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum184 (mem033 Elkies28.K28R032.datum184 hm2) ⟨6601, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134737

namespace Row134738
local instance : Fact (Nat.Prime 66749) := ⟨Elkies28.K28R032.datum185.prime⟩
noncomputable def split : SplitData 66749 where
  t0 := Elkies28.K28R032.datum185.translatedRoot
  t1 := Elkies28.K28R032.datum186.translatedRoot
  t2 := Elkies28.K28R032.datum187.translatedRoot
  exponent := Elkies28.K28R032.datum185.exponent
  root0 := Elkies28.K28R032.datum185.root
  root1 := Elkies28.K28R032.datum186.root
  root2 := Elkies28.K28R032.datum187.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134738)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6602, by decide⟩ ⟨6603, by decide⟩ ⟨6604, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134738) = [(6602, 2), (6603, 2), (6604, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum185 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum186 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum187 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum185 (mem033 Elkies28.K28R032.datum185 hm0) ⟨6602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum186 (mem033 Elkies28.K28R032.datum186 hm1) ⟨6603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum187 (mem033 Elkies28.K28R032.datum187 hm2) ⟨6604, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134738

namespace Row134739
local instance : Fact (Nat.Prime 66943) := ⟨Elkies28.K28R032.datum197.prime⟩
noncomputable def split : SplitData 66943 where
  t0 := Elkies28.K28R032.datum197.translatedRoot
  t1 := Elkies28.K28R032.datum198.translatedRoot
  t2 := Elkies28.K28R032.datum199.translatedRoot
  exponent := Elkies28.K28R032.datum197.exponent
  root0 := Elkies28.K28R032.datum197.root
  root1 := Elkies28.K28R032.datum198.root
  root2 := Elkies28.K28R032.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134739)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6614, by decide⟩ ⟨6615, by decide⟩ ⟨6616, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134739) = [(6614, 2), (6615, 2), (6616, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum197 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum198 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R032.datum199 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R032.datum197 (mem033 Elkies28.K28R032.datum197 hm0) ⟨6614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum198 (mem033 Elkies28.K28R032.datum198 hm1) ⟨6615, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R032.datum199 (mem033 Elkies28.K28R032.datum199 hm2) ⟨6616, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134739

namespace Row134740
local instance : Fact (Nat.Prime 66959) := ⟨Elkies28.K28R033.datum002.prime⟩
noncomputable def split : SplitData 66959 where
  t0 := Elkies28.K28R033.datum002.translatedRoot
  t1 := Elkies28.K28R033.datum003.translatedRoot
  t2 := Elkies28.K28R033.datum004.translatedRoot
  exponent := Elkies28.K28R033.datum002.exponent
  root0 := Elkies28.K28R033.datum002.root
  root1 := Elkies28.K28R033.datum003.root
  root2 := Elkies28.K28R033.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134740)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6619, by decide⟩ ⟨6620, by decide⟩ ⟨6621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134740) = [(6619, 2), (6620, 2), (6621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum002 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum003 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum004 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum002 (mem033 Elkies28.K28R033.datum002 hm0) ⟨6619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum003 (mem033 Elkies28.K28R033.datum003 hm1) ⟨6620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum004 (mem033 Elkies28.K28R033.datum004 hm2) ⟨6621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134740

namespace Row134741
local instance : Fact (Nat.Prime 67073) := ⟨Elkies28.K28R033.datum011.prime⟩
noncomputable def split : SplitData 67073 where
  t0 := Elkies28.K28R033.datum011.translatedRoot
  t1 := Elkies28.K28R033.datum012.translatedRoot
  t2 := Elkies28.K28R033.datum013.translatedRoot
  exponent := Elkies28.K28R033.datum011.exponent
  root0 := Elkies28.K28R033.datum011.root
  root1 := Elkies28.K28R033.datum012.root
  root2 := Elkies28.K28R033.datum013.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134741)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6628, by decide⟩ ⟨6629, by decide⟩ ⟨6630, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134741) = [(6628, 2), (6629, 2), (6630, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum011 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum012 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum013 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum011 (mem033 Elkies28.K28R033.datum011 hm0) ⟨6628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum012 (mem033 Elkies28.K28R033.datum012 hm1) ⟨6629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum013 (mem033 Elkies28.K28R033.datum013 hm2) ⟨6630, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134741

namespace Row134742
local instance : Fact (Nat.Prime 67181) := ⟨Elkies28.K28R033.datum019.prime⟩
noncomputable def split : SplitData 67181 where
  t0 := Elkies28.K28R033.datum019.translatedRoot
  t1 := Elkies28.K28R033.datum020.translatedRoot
  t2 := Elkies28.K28R033.datum021.translatedRoot
  exponent := Elkies28.K28R033.datum019.exponent
  root0 := Elkies28.K28R033.datum019.root
  root1 := Elkies28.K28R033.datum020.root
  root2 := Elkies28.K28R033.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134742)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6636, by decide⟩ ⟨6637, by decide⟩ ⟨6638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134742) = [(6636, 2), (6637, 2), (6638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum019 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum020 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum021 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum019 (mem033 Elkies28.K28R033.datum019 hm0) ⟨6636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum020 (mem033 Elkies28.K28R033.datum020 hm1) ⟨6637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum021 (mem033 Elkies28.K28R033.datum021 hm2) ⟨6638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134742

namespace Row134743
local instance : Fact (Nat.Prime 67189) := ⟨Elkies28.K28R033.datum022.prime⟩
noncomputable def split : SplitData 67189 where
  t0 := Elkies28.K28R033.datum022.translatedRoot
  t1 := Elkies28.K28R033.datum023.translatedRoot
  t2 := Elkies28.K28R033.datum024.translatedRoot
  exponent := Elkies28.K28R033.datum022.exponent
  root0 := Elkies28.K28R033.datum022.root
  root1 := Elkies28.K28R033.datum023.root
  root2 := Elkies28.K28R033.datum024.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134743)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6639, by decide⟩ ⟨6640, by decide⟩ ⟨6641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134743) = [(6639, 2), (6640, 2), (6641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum022 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum023 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum024 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum022 (mem033 Elkies28.K28R033.datum022 hm0) ⟨6639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum023 (mem033 Elkies28.K28R033.datum023 hm1) ⟨6640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum024 (mem033 Elkies28.K28R033.datum024 hm2) ⟨6641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134743

namespace Row134744
local instance : Fact (Nat.Prime 67213) := ⟨Elkies28.K28R033.datum026.prime⟩
noncomputable def split : SplitData 67213 where
  t0 := Elkies28.K28R033.datum026.translatedRoot
  t1 := Elkies28.K28R033.datum027.translatedRoot
  t2 := Elkies28.K28R033.datum028.translatedRoot
  exponent := Elkies28.K28R033.datum026.exponent
  root0 := Elkies28.K28R033.datum026.root
  root1 := Elkies28.K28R033.datum027.root
  root2 := Elkies28.K28R033.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134744)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6643, by decide⟩ ⟨6644, by decide⟩ ⟨6645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134744) = [(6643, 2), (6644, 2), (6645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum026 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum027 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum028 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum026 (mem033 Elkies28.K28R033.datum026 hm0) ⟨6643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum027 (mem033 Elkies28.K28R033.datum027 hm1) ⟨6644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum028 (mem033 Elkies28.K28R033.datum028 hm2) ⟨6645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134744

namespace Row134745
local instance : Fact (Nat.Prime 67247) := ⟨Elkies28.K28R033.datum032.prime⟩
noncomputable def split : SplitData 67247 where
  t0 := Elkies28.K28R033.datum032.translatedRoot
  t1 := Elkies28.K28R033.datum033.translatedRoot
  t2 := Elkies28.K28R033.datum034.translatedRoot
  exponent := Elkies28.K28R033.datum032.exponent
  root0 := Elkies28.K28R033.datum032.root
  root1 := Elkies28.K28R033.datum033.root
  root2 := Elkies28.K28R033.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134745)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6649, by decide⟩ ⟨6650, by decide⟩ ⟨6651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134745) = [(6649, 2), (6650, 2), (6651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum032 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum033 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum034 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum032 (mem033 Elkies28.K28R033.datum032 hm0) ⟨6649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum033 (mem033 Elkies28.K28R033.datum033 hm1) ⟨6650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum034 (mem033 Elkies28.K28R033.datum034 hm2) ⟨6651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134745

namespace Row134746
local instance : Fact (Nat.Prime 67399) := ⟨Elkies28.K28R033.datum042.prime⟩
noncomputable def split : SplitData 67399 where
  t0 := Elkies28.K28R033.datum042.translatedRoot
  t1 := Elkies28.K28R033.datum043.translatedRoot
  t2 := Elkies28.K28R033.datum044.translatedRoot
  exponent := Elkies28.K28R033.datum042.exponent
  root0 := Elkies28.K28R033.datum042.root
  root1 := Elkies28.K28R033.datum043.root
  root2 := Elkies28.K28R033.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134746)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6659, by decide⟩ ⟨6660, by decide⟩ ⟨6661, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134746) = [(6659, 2), (6660, 2), (6661, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum042 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum043 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum044 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum042 (mem033 Elkies28.K28R033.datum042 hm0) ⟨6659, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum043 (mem033 Elkies28.K28R033.datum043 hm1) ⟨6660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum044 (mem033 Elkies28.K28R033.datum044 hm2) ⟨6661, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134746

namespace Row134747
local instance : Fact (Nat.Prime 67409) := ⟨Elkies28.K28R033.datum045.prime⟩
noncomputable def split : SplitData 67409 where
  t0 := Elkies28.K28R033.datum045.translatedRoot
  t1 := Elkies28.K28R033.datum046.translatedRoot
  t2 := Elkies28.K28R033.datum047.translatedRoot
  exponent := Elkies28.K28R033.datum045.exponent
  root0 := Elkies28.K28R033.datum045.root
  root1 := Elkies28.K28R033.datum046.root
  root2 := Elkies28.K28R033.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 134747)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨6662, by decide⟩ ⟨6663, by decide⟩ ⟨6664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 134747) = [(6662, 2), (6663, 2), (6664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum045 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum046 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28R033.datum047 ∈ Elkies28.K28C033.rawData := by simp [Elkies28.K28C033.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28R033.datum045 (mem033 Elkies28.K28R033.datum045 hm0) ⟨6662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum046 (mem033 Elkies28.K28R033.datum046 hm1) ⟨6663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28R033.datum047 (mem033 Elkies28.K28R033.datum047 hm2) ⟨6664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row134747

def part000 : List (Fin 149155) := [rowFin 134648, rowFin 134649, rowFin 134650, rowFin 134651, rowFin 134652, rowFin 134653, rowFin 134654, rowFin 134655, rowFin 134656, rowFin 134657]

def part001 : List (Fin 149155) := [rowFin 134658, rowFin 134659, rowFin 134660, rowFin 134661, rowFin 134662, rowFin 134663, rowFin 134664, rowFin 134665, rowFin 134666, rowFin 134667]

def part002 : List (Fin 149155) := [rowFin 134668, rowFin 134669, rowFin 134670, rowFin 134671, rowFin 134672, rowFin 134673, rowFin 134674, rowFin 134675, rowFin 134676, rowFin 134677]

def part003 : List (Fin 149155) := [rowFin 134678, rowFin 134679, rowFin 134680, rowFin 134681, rowFin 134682, rowFin 134683, rowFin 134684, rowFin 134685, rowFin 134686, rowFin 134687]

def part004 : List (Fin 149155) := [rowFin 134688, rowFin 134689, rowFin 134690, rowFin 134691, rowFin 134692, rowFin 134693, rowFin 134694, rowFin 134695, rowFin 134696, rowFin 134697]

def part005 : List (Fin 149155) := [rowFin 134698, rowFin 134699, rowFin 134700, rowFin 134701, rowFin 134702, rowFin 134703, rowFin 134704, rowFin 134705, rowFin 134706, rowFin 134707]

def part006 : List (Fin 149155) := [rowFin 134708, rowFin 134709, rowFin 134710, rowFin 134711, rowFin 134712, rowFin 134713, rowFin 134714, rowFin 134715, rowFin 134716, rowFin 134717]

def part007 : List (Fin 149155) := [rowFin 134718, rowFin 134719, rowFin 134720, rowFin 134721, rowFin 134722, rowFin 134723, rowFin 134724, rowFin 134725, rowFin 134726, rowFin 134727]

def part008 : List (Fin 149155) := [rowFin 134728, rowFin 134729, rowFin 134730, rowFin 134731, rowFin 134732, rowFin 134733, rowFin 134734, rowFin 134735, rowFin 134736, rowFin 134737]

def part009 : List (Fin 149155) := [rowFin 134738, rowFin 134739, rowFin 134740, rowFin 134741, rowFin 134742, rowFin 134743, rowFin 134744, rowFin 134745, rowFin 134746, rowFin 134747]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134648.done (And.intro Row134649.done (And.intro Row134650.done (And.intro Row134651.done (And.intro Row134652.done (And.intro Row134653.done (And.intro Row134654.done (And.intro Row134655.done (And.intro Row134656.done (Row134657.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134658.done (And.intro Row134659.done (And.intro Row134660.done (And.intro Row134661.done (And.intro Row134662.done (And.intro Row134663.done (And.intro Row134664.done (And.intro Row134665.done (And.intro Row134666.done (Row134667.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134668.done (And.intro Row134669.done (And.intro Row134670.done (And.intro Row134671.done (And.intro Row134672.done (And.intro Row134673.done (And.intro Row134674.done (And.intro Row134675.done (And.intro Row134676.done (Row134677.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134678.done (And.intro Row134679.done (And.intro Row134680.done (And.intro Row134681.done (And.intro Row134682.done (And.intro Row134683.done (And.intro Row134684.done (And.intro Row134685.done (And.intro Row134686.done (Row134687.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134688.done (And.intro Row134689.done (And.intro Row134690.done (And.intro Row134691.done (And.intro Row134692.done (And.intro Row134693.done (And.intro Row134694.done (And.intro Row134695.done (And.intro Row134696.done (Row134697.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134698.done (And.intro Row134699.done (And.intro Row134700.done (And.intro Row134701.done (And.intro Row134702.done (And.intro Row134703.done (And.intro Row134704.done (And.intro Row134705.done (And.intro Row134706.done (Row134707.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134708.done (And.intro Row134709.done (And.intro Row134710.done (And.intro Row134711.done (And.intro Row134712.done (And.intro Row134713.done (And.intro Row134714.done (And.intro Row134715.done (And.intro Row134716.done (Row134717.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134718.done (And.intro Row134719.done (And.intro Row134720.done (And.intro Row134721.done (And.intro Row134722.done (And.intro Row134723.done (And.intro Row134724.done (And.intro Row134725.done (And.intro Row134726.done (Row134727.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134728.done (And.intro Row134729.done (And.intro Row134730.done (And.intro Row134731.done (And.intro Row134732.done (And.intro Row134733.done (And.intro Row134734.done (And.intro Row134735.done (And.intro Row134736.done (Row134737.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row134738.done (And.intro Row134739.done (And.intro Row134740.done (And.intro Row134741.done (And.intro Row134742.done (And.intro Row134743.done (And.intro Row134744.done (And.intro Row134745.done (And.intro Row134746.done (Row134747.done)))))))))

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
end Elkies28.ScalarShards.G011
