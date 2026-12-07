import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z001

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G082
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem242 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C242.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))

private lemma mem243 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C243.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem244 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C244.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem245 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C245.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N003.rawData,
    Elkies28.K28T00N030.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

namespace Row141748
local instance : Fact (Nat.Prime 592429) := ⟨Elkies28.K28Z001.datum070.prime⟩
noncomputable def split : SplitData 592429 where
  t0 := Elkies28.K28Z001.datum070.translatedRoot
  t1 := Elkies28.K28Z001.datum071.translatedRoot
  t2 := Elkies28.K28Z001.datum072.translatedRoot
  exponent := Elkies28.K28Z001.datum070.exponent
  root0 := Elkies28.K28Z001.datum070.root
  root1 := Elkies28.K28Z001.datum071.root
  root2 := Elkies28.K28Z001.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141748)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48487, by decide⟩ ⟨48488, by decide⟩ ⟨48489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141748) = [(48487, 2), (48488, 2), (48489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum070 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum071 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum072 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum070 (mem242 Elkies28.K28Z001.datum070 hm0) ⟨48487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum071 (mem242 Elkies28.K28Z001.datum071 hm1) ⟨48488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum072 (mem242 Elkies28.K28Z001.datum072 hm2) ⟨48489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141748

namespace Row141749
local instance : Fact (Nat.Prime 592507) := ⟨Elkies28.K28Z001.datum077.prime⟩
noncomputable def split : SplitData 592507 where
  t0 := Elkies28.K28Z001.datum077.translatedRoot
  t1 := Elkies28.K28Z001.datum078.translatedRoot
  t2 := Elkies28.K28Z001.datum079.translatedRoot
  exponent := Elkies28.K28Z001.datum077.exponent
  root0 := Elkies28.K28Z001.datum077.root
  root1 := Elkies28.K28Z001.datum078.root
  root2 := Elkies28.K28Z001.datum079.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141749)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48494, by decide⟩ ⟨48495, by decide⟩ ⟨48496, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141749) = [(48494, 2), (48495, 2), (48496, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum077 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum078 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum079 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum077 (mem242 Elkies28.K28Z001.datum077 hm0) ⟨48494, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum078 (mem242 Elkies28.K28Z001.datum078 hm1) ⟨48495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum079 (mem242 Elkies28.K28Z001.datum079 hm2) ⟨48496, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141749

namespace Row141750
local instance : Fact (Nat.Prime 592621) := ⟨Elkies28.K28Z001.datum085.prime⟩
noncomputable def split : SplitData 592621 where
  t0 := Elkies28.K28Z001.datum085.translatedRoot
  t1 := Elkies28.K28Z001.datum086.translatedRoot
  t2 := Elkies28.K28Z001.datum087.translatedRoot
  exponent := Elkies28.K28Z001.datum085.exponent
  root0 := Elkies28.K28Z001.datum085.root
  root1 := Elkies28.K28Z001.datum086.root
  root2 := Elkies28.K28Z001.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141750)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48502, by decide⟩ ⟨48503, by decide⟩ ⟨48504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141750) = [(48502, 2), (48503, 2), (48504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum085 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum086 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum087 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum085 (mem242 Elkies28.K28Z001.datum085 hm0) ⟨48502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum086 (mem242 Elkies28.K28Z001.datum086 hm1) ⟨48503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum087 (mem242 Elkies28.K28Z001.datum087 hm2) ⟨48504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141750

namespace Row141751
local instance : Fact (Nat.Prime 592663) := ⟨Elkies28.K28Z001.datum090.prime⟩
noncomputable def split : SplitData 592663 where
  t0 := Elkies28.K28Z001.datum090.translatedRoot
  t1 := Elkies28.K28Z001.datum091.translatedRoot
  t2 := Elkies28.K28Z001.datum092.translatedRoot
  exponent := Elkies28.K28Z001.datum090.exponent
  root0 := Elkies28.K28Z001.datum090.root
  root1 := Elkies28.K28Z001.datum091.root
  root2 := Elkies28.K28Z001.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141751)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48507, by decide⟩ ⟨48508, by decide⟩ ⟨48509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141751) = [(48507, 2), (48508, 2), (48509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum090 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum091 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum092 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum090 (mem242 Elkies28.K28Z001.datum090 hm0) ⟨48507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum091 (mem242 Elkies28.K28Z001.datum091 hm1) ⟨48508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum092 (mem242 Elkies28.K28Z001.datum092 hm2) ⟨48509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141751

namespace Row141752
local instance : Fact (Nat.Prime 592723) := ⟨Elkies28.K28Z001.datum094.prime⟩
noncomputable def split : SplitData 592723 where
  t0 := Elkies28.K28Z001.datum094.translatedRoot
  t1 := Elkies28.K28Z001.datum095.translatedRoot
  t2 := Elkies28.K28Z001.datum096.translatedRoot
  exponent := Elkies28.K28Z001.datum094.exponent
  root0 := Elkies28.K28Z001.datum094.root
  root1 := Elkies28.K28Z001.datum095.root
  root2 := Elkies28.K28Z001.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141752)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48511, by decide⟩ ⟨48512, by decide⟩ ⟨48513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141752) = [(48511, 2), (48512, 2), (48513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum094 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum095 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum096 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum094 (mem242 Elkies28.K28Z001.datum094 hm0) ⟨48511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum095 (mem242 Elkies28.K28Z001.datum095 hm1) ⟨48512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum096 (mem242 Elkies28.K28Z001.datum096 hm2) ⟨48513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141752

namespace Row141753
local instance : Fact (Nat.Prime 592759) := ⟨Elkies28.K28Z001.datum100.prime⟩
noncomputable def split : SplitData 592759 where
  t0 := Elkies28.K28Z001.datum100.translatedRoot
  t1 := Elkies28.K28Z001.datum101.translatedRoot
  t2 := Elkies28.K28Z001.datum102.translatedRoot
  exponent := Elkies28.K28Z001.datum100.exponent
  root0 := Elkies28.K28Z001.datum100.root
  root1 := Elkies28.K28Z001.datum101.root
  root2 := Elkies28.K28Z001.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141753)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48517, by decide⟩ ⟨48518, by decide⟩ ⟨48519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141753) = [(48517, 2), (48518, 2), (48519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum100 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum101 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum102 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum100 (mem242 Elkies28.K28Z001.datum100 hm0) ⟨48517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum101 (mem242 Elkies28.K28Z001.datum101 hm1) ⟨48518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum102 (mem242 Elkies28.K28Z001.datum102 hm2) ⟨48519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141753

namespace Row141754
local instance : Fact (Nat.Prime 592793) := ⟨Elkies28.K28Z001.datum103.prime⟩
noncomputable def split : SplitData 592793 where
  t0 := Elkies28.K28Z001.datum103.translatedRoot
  t1 := Elkies28.K28Z001.datum104.translatedRoot
  t2 := Elkies28.K28Z001.datum105.translatedRoot
  exponent := Elkies28.K28Z001.datum103.exponent
  root0 := Elkies28.K28Z001.datum103.root
  root1 := Elkies28.K28Z001.datum104.root
  root2 := Elkies28.K28Z001.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141754)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48520, by decide⟩ ⟨48521, by decide⟩ ⟨48522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141754) = [(48520, 2), (48521, 2), (48522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum103 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum104 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum105 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum103 (mem242 Elkies28.K28Z001.datum103 hm0) ⟨48520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum104 (mem242 Elkies28.K28Z001.datum104 hm1) ⟨48521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum105 (mem242 Elkies28.K28Z001.datum105 hm2) ⟨48522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141754

namespace Row141755
local instance : Fact (Nat.Prime 592873) := ⟨Elkies28.K28Z001.datum109.prime⟩
noncomputable def split : SplitData 592873 where
  t0 := Elkies28.K28Z001.datum109.translatedRoot
  t1 := Elkies28.K28Z001.datum110.translatedRoot
  t2 := Elkies28.K28Z001.datum111.translatedRoot
  exponent := Elkies28.K28Z001.datum109.exponent
  root0 := Elkies28.K28Z001.datum109.root
  root1 := Elkies28.K28Z001.datum110.root
  root2 := Elkies28.K28Z001.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141755)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48526, by decide⟩ ⟨48527, by decide⟩ ⟨48528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141755) = [(48526, 2), (48527, 2), (48528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum109 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum110 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum111 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum109 (mem242 Elkies28.K28Z001.datum109 hm0) ⟨48526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum110 (mem242 Elkies28.K28Z001.datum110 hm1) ⟨48527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum111 (mem242 Elkies28.K28Z001.datum111 hm2) ⟨48528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141755

namespace Row141756
local instance : Fact (Nat.Prime 593029) := ⟨Elkies28.K28Z001.datum118.prime⟩
noncomputable def split : SplitData 593029 where
  t0 := Elkies28.K28Z001.datum118.translatedRoot
  t1 := Elkies28.K28Z001.datum119.translatedRoot
  t2 := Elkies28.K28Z001.datum120.translatedRoot
  exponent := Elkies28.K28Z001.datum118.exponent
  root0 := Elkies28.K28Z001.datum118.root
  root1 := Elkies28.K28Z001.datum119.root
  root2 := Elkies28.K28Z001.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141756)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48535, by decide⟩ ⟨48536, by decide⟩ ⟨48537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141756) = [(48535, 2), (48536, 2), (48537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum118 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum119 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum120 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum118 (mem242 Elkies28.K28Z001.datum118 hm0) ⟨48535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum119 (mem242 Elkies28.K28Z001.datum119 hm1) ⟨48536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum120 (mem242 Elkies28.K28Z001.datum120 hm2) ⟨48537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141756

namespace Row141757
local instance : Fact (Nat.Prime 593051) := ⟨Elkies28.K28Z001.datum122.prime⟩
noncomputable def split : SplitData 593051 where
  t0 := Elkies28.K28Z001.datum122.translatedRoot
  t1 := Elkies28.K28Z001.datum123.translatedRoot
  t2 := Elkies28.K28Z001.datum124.translatedRoot
  exponent := Elkies28.K28Z001.datum122.exponent
  root0 := Elkies28.K28Z001.datum122.root
  root1 := Elkies28.K28Z001.datum123.root
  root2 := Elkies28.K28Z001.datum124.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141757)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48539, by decide⟩ ⟨48540, by decide⟩ ⟨48541, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141757) = [(48539, 2), (48540, 2), (48541, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum122 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum123 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum124 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum122 (mem242 Elkies28.K28Z001.datum122 hm0) ⟨48539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum123 (mem242 Elkies28.K28Z001.datum123 hm1) ⟨48540, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum124 (mem242 Elkies28.K28Z001.datum124 hm2) ⟨48541, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141757

namespace Row141758
local instance : Fact (Nat.Prime 593141) := ⟨Elkies28.K28Z001.datum129.prime⟩
noncomputable def split : SplitData 593141 where
  t0 := Elkies28.K28Z001.datum129.translatedRoot
  t1 := Elkies28.K28Z001.datum130.translatedRoot
  t2 := Elkies28.K28Z001.datum131.translatedRoot
  exponent := Elkies28.K28Z001.datum129.exponent
  root0 := Elkies28.K28Z001.datum129.root
  root1 := Elkies28.K28Z001.datum130.root
  root2 := Elkies28.K28Z001.datum131.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141758)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48546, by decide⟩ ⟨48547, by decide⟩ ⟨48548, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141758) = [(48546, 2), (48547, 2), (48548, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum129 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum130 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum131 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum129 (mem242 Elkies28.K28Z001.datum129 hm0) ⟨48546, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum130 (mem242 Elkies28.K28Z001.datum130 hm1) ⟨48547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum131 (mem242 Elkies28.K28Z001.datum131 hm2) ⟨48548, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141758

namespace Row141759
local instance : Fact (Nat.Prime 593261) := ⟨Elkies28.K28Z001.datum142.prime⟩
noncomputable def split : SplitData 593261 where
  t0 := Elkies28.K28Z001.datum142.translatedRoot
  t1 := Elkies28.K28Z001.datum143.translatedRoot
  t2 := Elkies28.K28Z001.datum144.translatedRoot
  exponent := Elkies28.K28Z001.datum142.exponent
  root0 := Elkies28.K28Z001.datum142.root
  root1 := Elkies28.K28Z001.datum143.root
  root2 := Elkies28.K28Z001.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141759)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48559, by decide⟩ ⟨48560, by decide⟩ ⟨48561, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141759) = [(48559, 2), (48560, 2), (48561, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum142 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum143 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum144 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum142 (mem242 Elkies28.K28Z001.datum142 hm0) ⟨48559, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum143 (mem242 Elkies28.K28Z001.datum143 hm1) ⟨48560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum144 (mem242 Elkies28.K28Z001.datum144 hm2) ⟨48561, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141759

namespace Row141760
local instance : Fact (Nat.Prime 593387) := ⟨Elkies28.K28Z001.datum150.prime⟩
noncomputable def split : SplitData 593387 where
  t0 := Elkies28.K28Z001.datum150.translatedRoot
  t1 := Elkies28.K28Z001.datum151.translatedRoot
  t2 := Elkies28.K28Z001.datum152.translatedRoot
  exponent := Elkies28.K28Z001.datum150.exponent
  root0 := Elkies28.K28Z001.datum150.root
  root1 := Elkies28.K28Z001.datum151.root
  root2 := Elkies28.K28Z001.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141760)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48567, by decide⟩ ⟨48568, by decide⟩ ⟨48569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141760) = [(48567, 2), (48568, 2), (48569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum150 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum151 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum152 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum150 (mem242 Elkies28.K28Z001.datum150 hm0) ⟨48567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum151 (mem242 Elkies28.K28Z001.datum151 hm1) ⟨48568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum152 (mem242 Elkies28.K28Z001.datum152 hm2) ⟨48569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141760

namespace Row141761
local instance : Fact (Nat.Prime 593473) := ⟨Elkies28.K28Z001.datum156.prime⟩
noncomputable def split : SplitData 593473 where
  t0 := Elkies28.K28Z001.datum156.translatedRoot
  t1 := Elkies28.K28Z001.datum157.translatedRoot
  t2 := Elkies28.K28Z001.datum158.translatedRoot
  exponent := Elkies28.K28Z001.datum156.exponent
  root0 := Elkies28.K28Z001.datum156.root
  root1 := Elkies28.K28Z001.datum157.root
  root2 := Elkies28.K28Z001.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141761)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48573, by decide⟩ ⟨48574, by decide⟩ ⟨48575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141761) = [(48573, 2), (48574, 2), (48575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum156 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum157 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum158 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum156 (mem242 Elkies28.K28Z001.datum156 hm0) ⟨48573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum157 (mem242 Elkies28.K28Z001.datum157 hm1) ⟨48574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum158 (mem242 Elkies28.K28Z001.datum158 hm2) ⟨48575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141761

namespace Row141762
local instance : Fact (Nat.Prime 593491) := ⟨Elkies28.K28Z001.datum159.prime⟩
noncomputable def split : SplitData 593491 where
  t0 := Elkies28.K28Z001.datum159.translatedRoot
  t1 := Elkies28.K28Z001.datum160.translatedRoot
  t2 := Elkies28.K28Z001.datum161.translatedRoot
  exponent := Elkies28.K28Z001.datum159.exponent
  root0 := Elkies28.K28Z001.datum159.root
  root1 := Elkies28.K28Z001.datum160.root
  root2 := Elkies28.K28Z001.datum161.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141762)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48576, by decide⟩ ⟨48577, by decide⟩ ⟨48578, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141762) = [(48576, 2), (48577, 2), (48578, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum159 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum160 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum161 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum159 (mem242 Elkies28.K28Z001.datum159 hm0) ⟨48576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum160 (mem242 Elkies28.K28Z001.datum160 hm1) ⟨48577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum161 (mem242 Elkies28.K28Z001.datum161 hm2) ⟨48578, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141762

namespace Row141763
local instance : Fact (Nat.Prime 593519) := ⟨Elkies28.K28Z001.datum164.prime⟩
noncomputable def split : SplitData 593519 where
  t0 := Elkies28.K28Z001.datum164.translatedRoot
  t1 := Elkies28.K28Z001.datum165.translatedRoot
  t2 := Elkies28.K28Z001.datum166.translatedRoot
  exponent := Elkies28.K28Z001.datum164.exponent
  root0 := Elkies28.K28Z001.datum164.root
  root1 := Elkies28.K28Z001.datum165.root
  root2 := Elkies28.K28Z001.datum166.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141763)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48581, by decide⟩ ⟨48582, by decide⟩ ⟨48583, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141763) = [(48581, 2), (48582, 2), (48583, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum164 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum165 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum166 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum164 (mem242 Elkies28.K28Z001.datum164 hm0) ⟨48581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum165 (mem242 Elkies28.K28Z001.datum165 hm1) ⟨48582, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum166 (mem242 Elkies28.K28Z001.datum166 hm2) ⟨48583, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141763

namespace Row141764
local instance : Fact (Nat.Prime 593573) := ⟨Elkies28.K28Z001.datum167.prime⟩
noncomputable def split : SplitData 593573 where
  t0 := Elkies28.K28Z001.datum167.translatedRoot
  t1 := Elkies28.K28Z001.datum168.translatedRoot
  t2 := Elkies28.K28Z001.datum169.translatedRoot
  exponent := Elkies28.K28Z001.datum167.exponent
  root0 := Elkies28.K28Z001.datum167.root
  root1 := Elkies28.K28Z001.datum168.root
  root2 := Elkies28.K28Z001.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141764)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48584, by decide⟩ ⟨48585, by decide⟩ ⟨48586, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141764) = [(48584, 2), (48585, 2), (48586, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum167 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum168 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum169 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum167 (mem242 Elkies28.K28Z001.datum167 hm0) ⟨48584, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum168 (mem242 Elkies28.K28Z001.datum168 hm1) ⟨48585, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum169 (mem242 Elkies28.K28Z001.datum169 hm2) ⟨48586, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141764

namespace Row141765
local instance : Fact (Nat.Prime 593851) := ⟨Elkies28.K28Z001.datum175.prime⟩
noncomputable def split : SplitData 593851 where
  t0 := Elkies28.K28Z001.datum175.translatedRoot
  t1 := Elkies28.K28Z001.datum176.translatedRoot
  t2 := Elkies28.K28Z001.datum177.translatedRoot
  exponent := Elkies28.K28Z001.datum175.exponent
  root0 := Elkies28.K28Z001.datum175.root
  root1 := Elkies28.K28Z001.datum176.root
  root2 := Elkies28.K28Z001.datum177.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141765)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48592, by decide⟩ ⟨48593, by decide⟩ ⟨48594, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141765) = [(48592, 2), (48593, 2), (48594, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum175 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum176 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum177 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum175 (mem242 Elkies28.K28Z001.datum175 hm0) ⟨48592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum176 (mem242 Elkies28.K28Z001.datum176 hm1) ⟨48593, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum177 (mem242 Elkies28.K28Z001.datum177 hm2) ⟨48594, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141765

namespace Row141766
local instance : Fact (Nat.Prime 593933) := ⟨Elkies28.K28Z001.datum179.prime⟩
noncomputable def split : SplitData 593933 where
  t0 := Elkies28.K28Z001.datum179.translatedRoot
  t1 := Elkies28.K28Z001.datum180.translatedRoot
  t2 := Elkies28.K28Z001.datum181.translatedRoot
  exponent := Elkies28.K28Z001.datum179.exponent
  root0 := Elkies28.K28Z001.datum179.root
  root1 := Elkies28.K28Z001.datum180.root
  root2 := Elkies28.K28Z001.datum181.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141766)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48596, by decide⟩ ⟨48597, by decide⟩ ⟨48598, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141766) = [(48596, 2), (48597, 2), (48598, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum179 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum180 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum181 ∈ Elkies28.K28C242.rawData := by simp [Elkies28.K28C242.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum179 (mem242 Elkies28.K28Z001.datum179 hm0) ⟨48596, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum180 (mem242 Elkies28.K28Z001.datum180 hm1) ⟨48597, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum181 (mem242 Elkies28.K28Z001.datum181 hm2) ⟨48598, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141766

namespace Row141767
local instance : Fact (Nat.Prime 594203) := ⟨Elkies28.K28Z001.datum196.prime⟩
noncomputable def split : SplitData 594203 where
  t0 := Elkies28.K28Z001.datum196.translatedRoot
  t1 := Elkies28.K28Z001.datum197.translatedRoot
  t2 := Elkies28.K28Z001.datum198.translatedRoot
  exponent := Elkies28.K28Z001.datum196.exponent
  root0 := Elkies28.K28Z001.datum196.root
  root1 := Elkies28.K28Z001.datum197.root
  root2 := Elkies28.K28Z001.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141767)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48613, by decide⟩ ⟨48614, by decide⟩ ⟨48615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141767) = [(48613, 2), (48614, 2), (48615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum196 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum197 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum198 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum196 (mem243 Elkies28.K28Z001.datum196 hm0) ⟨48613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum197 (mem243 Elkies28.K28Z001.datum197 hm1) ⟨48614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum198 (mem243 Elkies28.K28Z001.datum198 hm2) ⟨48615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141767

namespace Row141768
local instance : Fact (Nat.Prime 594281) := ⟨Elkies28.K28Z001.datum202.prime⟩
noncomputable def split : SplitData 594281 where
  t0 := Elkies28.K28Z001.datum202.translatedRoot
  t1 := Elkies28.K28Z001.datum203.translatedRoot
  t2 := Elkies28.K28Z001.datum204.translatedRoot
  exponent := Elkies28.K28Z001.datum202.exponent
  root0 := Elkies28.K28Z001.datum202.root
  root1 := Elkies28.K28Z001.datum203.root
  root2 := Elkies28.K28Z001.datum204.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141768)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48619, by decide⟩ ⟨48620, by decide⟩ ⟨48621, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141768) = [(48619, 2), (48620, 2), (48621, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum202 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum203 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum204 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum202 (mem243 Elkies28.K28Z001.datum202 hm0) ⟨48619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum203 (mem243 Elkies28.K28Z001.datum203 hm1) ⟨48620, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum204 (mem243 Elkies28.K28Z001.datum204 hm2) ⟨48621, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141768

namespace Row141769
local instance : Fact (Nat.Prime 594283) := ⟨Elkies28.K28Z001.datum205.prime⟩
noncomputable def split : SplitData 594283 where
  t0 := Elkies28.K28Z001.datum205.translatedRoot
  t1 := Elkies28.K28Z001.datum206.translatedRoot
  t2 := Elkies28.K28Z001.datum207.translatedRoot
  exponent := Elkies28.K28Z001.datum205.exponent
  root0 := Elkies28.K28Z001.datum205.root
  root1 := Elkies28.K28Z001.datum206.root
  root2 := Elkies28.K28Z001.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141769)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48622, by decide⟩ ⟨48623, by decide⟩ ⟨48624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141769) = [(48622, 2), (48623, 2), (48624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum205 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum206 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum207 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum205 (mem243 Elkies28.K28Z001.datum205 hm0) ⟨48622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum206 (mem243 Elkies28.K28Z001.datum206 hm1) ⟨48623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum207 (mem243 Elkies28.K28Z001.datum207 hm2) ⟨48624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141769

namespace Row141770
local instance : Fact (Nat.Prime 594313) := ⟨Elkies28.K28Z001.datum209.prime⟩
noncomputable def split : SplitData 594313 where
  t0 := Elkies28.K28Z001.datum209.translatedRoot
  t1 := Elkies28.K28Z001.datum210.translatedRoot
  t2 := Elkies28.K28Z001.datum211.translatedRoot
  exponent := Elkies28.K28Z001.datum209.exponent
  root0 := Elkies28.K28Z001.datum209.root
  root1 := Elkies28.K28Z001.datum210.root
  root2 := Elkies28.K28Z001.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141770)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48626, by decide⟩ ⟨48627, by decide⟩ ⟨48628, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141770) = [(48626, 2), (48627, 2), (48628, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum209 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum210 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum211 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum209 (mem243 Elkies28.K28Z001.datum209 hm0) ⟨48626, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum210 (mem243 Elkies28.K28Z001.datum210 hm1) ⟨48627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum211 (mem243 Elkies28.K28Z001.datum211 hm2) ⟨48628, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141770

namespace Row141771
local instance : Fact (Nat.Prime 594533) := ⟨Elkies28.K28Z001.datum223.prime⟩
noncomputable def split : SplitData 594533 where
  t0 := Elkies28.K28Z001.datum223.translatedRoot
  t1 := Elkies28.K28Z001.datum224.translatedRoot
  t2 := Elkies28.K28Z001.datum225.translatedRoot
  exponent := Elkies28.K28Z001.datum223.exponent
  root0 := Elkies28.K28Z001.datum223.root
  root1 := Elkies28.K28Z001.datum224.root
  root2 := Elkies28.K28Z001.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141771)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48640, by decide⟩ ⟨48641, by decide⟩ ⟨48642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141771) = [(48640, 2), (48641, 2), (48642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum223 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum224 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum225 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum223 (mem243 Elkies28.K28Z001.datum223 hm0) ⟨48640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum224 (mem243 Elkies28.K28Z001.datum224 hm1) ⟨48641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum225 (mem243 Elkies28.K28Z001.datum225 hm2) ⟨48642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141771

namespace Row141772
local instance : Fact (Nat.Prime 594551) := ⟨Elkies28.K28Z001.datum226.prime⟩
noncomputable def split : SplitData 594551 where
  t0 := Elkies28.K28Z001.datum226.translatedRoot
  t1 := Elkies28.K28Z001.datum227.translatedRoot
  t2 := Elkies28.K28Z001.datum228.translatedRoot
  exponent := Elkies28.K28Z001.datum226.exponent
  root0 := Elkies28.K28Z001.datum226.root
  root1 := Elkies28.K28Z001.datum227.root
  root2 := Elkies28.K28Z001.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141772)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48643, by decide⟩ ⟨48644, by decide⟩ ⟨48645, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141772) = [(48643, 2), (48644, 2), (48645, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum226 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum227 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum228 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum226 (mem243 Elkies28.K28Z001.datum226 hm0) ⟨48643, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum227 (mem243 Elkies28.K28Z001.datum227 hm1) ⟨48644, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum228 (mem243 Elkies28.K28Z001.datum228 hm2) ⟨48645, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141772

namespace Row141773
local instance : Fact (Nat.Prime 594889) := ⟨Elkies28.K28Z001.datum245.prime⟩
noncomputable def split : SplitData 594889 where
  t0 := Elkies28.K28Z001.datum245.translatedRoot
  t1 := Elkies28.K28Z001.datum246.translatedRoot
  t2 := Elkies28.K28Z001.datum247.translatedRoot
  exponent := Elkies28.K28Z001.datum245.exponent
  root0 := Elkies28.K28Z001.datum245.root
  root1 := Elkies28.K28Z001.datum246.root
  root2 := Elkies28.K28Z001.datum247.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141773)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48662, by decide⟩ ⟨48663, by decide⟩ ⟨48664, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141773) = [(48662, 2), (48663, 2), (48664, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum245 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum246 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum247 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum245 (mem243 Elkies28.K28Z001.datum245 hm0) ⟨48662, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum246 (mem243 Elkies28.K28Z001.datum246 hm1) ⟨48663, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum247 (mem243 Elkies28.K28Z001.datum247 hm2) ⟨48664, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141773

namespace Row141774
local instance : Fact (Nat.Prime 594899) := ⟨Elkies28.K28Z001.datum248.prime⟩
noncomputable def split : SplitData 594899 where
  t0 := Elkies28.K28Z001.datum248.translatedRoot
  t1 := Elkies28.K28Z001.datum249.translatedRoot
  t2 := Elkies28.K28Z001.datum250.translatedRoot
  exponent := Elkies28.K28Z001.datum248.exponent
  root0 := Elkies28.K28Z001.datum248.root
  root1 := Elkies28.K28Z001.datum249.root
  root2 := Elkies28.K28Z001.datum250.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141774)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48665, by decide⟩ ⟨48666, by decide⟩ ⟨48667, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141774) = [(48665, 2), (48666, 2), (48667, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum248 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum249 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum250 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum248 (mem243 Elkies28.K28Z001.datum248 hm0) ⟨48665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum249 (mem243 Elkies28.K28Z001.datum249 hm1) ⟨48666, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum250 (mem243 Elkies28.K28Z001.datum250 hm2) ⟨48667, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141774

namespace Row141775
local instance : Fact (Nat.Prime 594929) := ⟨Elkies28.K28Z001.datum252.prime⟩
noncomputable def split : SplitData 594929 where
  t0 := Elkies28.K28Z001.datum252.translatedRoot
  t1 := Elkies28.K28Z001.datum253.translatedRoot
  t2 := Elkies28.K28Z001.datum254.translatedRoot
  exponent := Elkies28.K28Z001.datum252.exponent
  root0 := Elkies28.K28Z001.datum252.root
  root1 := Elkies28.K28Z001.datum253.root
  root2 := Elkies28.K28Z001.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141775)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48669, by decide⟩ ⟨48670, by decide⟩ ⟨48671, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141775) = [(48669, 2), (48670, 2), (48671, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum252 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum253 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum254 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum252 (mem243 Elkies28.K28Z001.datum252 hm0) ⟨48669, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum253 (mem243 Elkies28.K28Z001.datum253 hm1) ⟨48670, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum254 (mem243 Elkies28.K28Z001.datum254 hm2) ⟨48671, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141775

namespace Row141776
local instance : Fact (Nat.Prime 594989) := ⟨Elkies28.K28Z001.datum256.prime⟩
noncomputable def split : SplitData 594989 where
  t0 := Elkies28.K28Z001.datum256.translatedRoot
  t1 := Elkies28.K28Z001.datum257.translatedRoot
  t2 := Elkies28.K28Z001.datum258.translatedRoot
  exponent := Elkies28.K28Z001.datum256.exponent
  root0 := Elkies28.K28Z001.datum256.root
  root1 := Elkies28.K28Z001.datum257.root
  root2 := Elkies28.K28Z001.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141776)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48673, by decide⟩ ⟨48674, by decide⟩ ⟨48675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141776) = [(48673, 2), (48674, 2), (48675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum256 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum257 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum258 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum256 (mem243 Elkies28.K28Z001.datum256 hm0) ⟨48673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum257 (mem243 Elkies28.K28Z001.datum257 hm1) ⟨48674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum258 (mem243 Elkies28.K28Z001.datum258 hm2) ⟨48675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141776

namespace Row141777
local instance : Fact (Nat.Prime 595043) := ⟨Elkies28.K28Z001.datum261.prime⟩
noncomputable def split : SplitData 595043 where
  t0 := Elkies28.K28Z001.datum261.translatedRoot
  t1 := Elkies28.K28Z001.datum262.translatedRoot
  t2 := Elkies28.K28Z001.datum263.translatedRoot
  exponent := Elkies28.K28Z001.datum261.exponent
  root0 := Elkies28.K28Z001.datum261.root
  root1 := Elkies28.K28Z001.datum262.root
  root2 := Elkies28.K28Z001.datum263.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141777)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48678, by decide⟩ ⟨48679, by decide⟩ ⟨48680, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141777) = [(48678, 2), (48679, 2), (48680, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum261 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum262 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum263 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum261 (mem243 Elkies28.K28Z001.datum261 hm0) ⟨48678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum262 (mem243 Elkies28.K28Z001.datum262 hm1) ⟨48679, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum263 (mem243 Elkies28.K28Z001.datum263 hm2) ⟨48680, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141777

namespace Row141778
local instance : Fact (Nat.Prime 595081) := ⟨Elkies28.K28Z001.datum266.prime⟩
noncomputable def split : SplitData 595081 where
  t0 := Elkies28.K28Z001.datum266.translatedRoot
  t1 := Elkies28.K28Z001.datum267.translatedRoot
  t2 := Elkies28.K28Z001.datum268.translatedRoot
  exponent := Elkies28.K28Z001.datum266.exponent
  root0 := Elkies28.K28Z001.datum266.root
  root1 := Elkies28.K28Z001.datum267.root
  root2 := Elkies28.K28Z001.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141778)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48683, by decide⟩ ⟨48684, by decide⟩ ⟨48685, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141778) = [(48683, 2), (48684, 2), (48685, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum266 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum267 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum268 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum266 (mem243 Elkies28.K28Z001.datum266 hm0) ⟨48683, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum267 (mem243 Elkies28.K28Z001.datum267 hm1) ⟨48684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum268 (mem243 Elkies28.K28Z001.datum268 hm2) ⟨48685, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141778

namespace Row141779
local instance : Fact (Nat.Prime 595123) := ⟨Elkies28.K28Z001.datum271.prime⟩
noncomputable def split : SplitData 595123 where
  t0 := Elkies28.K28Z001.datum271.translatedRoot
  t1 := Elkies28.K28Z001.datum272.translatedRoot
  t2 := Elkies28.K28Z001.datum273.translatedRoot
  exponent := Elkies28.K28Z001.datum271.exponent
  root0 := Elkies28.K28Z001.datum271.root
  root1 := Elkies28.K28Z001.datum272.root
  root2 := Elkies28.K28Z001.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141779)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48688, by decide⟩ ⟨48689, by decide⟩ ⟨48690, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141779) = [(48688, 2), (48689, 2), (48690, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum271 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum272 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum273 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum271 (mem243 Elkies28.K28Z001.datum271 hm0) ⟨48688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum272 (mem243 Elkies28.K28Z001.datum272 hm1) ⟨48689, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum273 (mem243 Elkies28.K28Z001.datum273 hm2) ⟨48690, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141779

namespace Row141780
local instance : Fact (Nat.Prime 595333) := ⟨Elkies28.K28Z001.datum290.prime⟩
noncomputable def split : SplitData 595333 where
  t0 := Elkies28.K28Z001.datum290.translatedRoot
  t1 := Elkies28.K28Z001.datum291.translatedRoot
  t2 := Elkies28.K28Z001.datum292.translatedRoot
  exponent := Elkies28.K28Z001.datum290.exponent
  root0 := Elkies28.K28Z001.datum290.root
  root1 := Elkies28.K28Z001.datum291.root
  root2 := Elkies28.K28Z001.datum292.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141780)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48707, by decide⟩ ⟨48708, by decide⟩ ⟨48709, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141780) = [(48707, 2), (48708, 2), (48709, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum290 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum291 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum292 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum290 (mem243 Elkies28.K28Z001.datum290 hm0) ⟨48707, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum291 (mem243 Elkies28.K28Z001.datum291 hm1) ⟨48708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum292 (mem243 Elkies28.K28Z001.datum292 hm2) ⟨48709, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141780

namespace Row141781
local instance : Fact (Nat.Prime 595379) := ⟨Elkies28.K28Z001.datum296.prime⟩
noncomputable def split : SplitData 595379 where
  t0 := Elkies28.K28Z001.datum296.translatedRoot
  t1 := Elkies28.K28Z001.datum297.translatedRoot
  t2 := Elkies28.K28Z001.datum298.translatedRoot
  exponent := Elkies28.K28Z001.datum296.exponent
  root0 := Elkies28.K28Z001.datum296.root
  root1 := Elkies28.K28Z001.datum297.root
  root2 := Elkies28.K28Z001.datum298.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141781)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48713, by decide⟩ ⟨48714, by decide⟩ ⟨48715, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141781) = [(48713, 2), (48714, 2), (48715, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum296 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum297 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum298 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum296 (mem243 Elkies28.K28Z001.datum296 hm0) ⟨48713, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum297 (mem243 Elkies28.K28Z001.datum297 hm1) ⟨48714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum298 (mem243 Elkies28.K28Z001.datum298 hm2) ⟨48715, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141781

namespace Row141782
local instance : Fact (Nat.Prime 595381) := ⟨Elkies28.K28Z001.datum299.prime⟩
noncomputable def split : SplitData 595381 where
  t0 := Elkies28.K28Z001.datum299.translatedRoot
  t1 := Elkies28.K28Z001.datum300.translatedRoot
  t2 := Elkies28.K28Z001.datum301.translatedRoot
  exponent := Elkies28.K28Z001.datum299.exponent
  root0 := Elkies28.K28Z001.datum299.root
  root1 := Elkies28.K28Z001.datum300.root
  root2 := Elkies28.K28Z001.datum301.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141782)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48716, by decide⟩ ⟨48717, by decide⟩ ⟨48718, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141782) = [(48716, 2), (48717, 2), (48718, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum299 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum300 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum301 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum299 (mem243 Elkies28.K28Z001.datum299 hm0) ⟨48716, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum300 (mem243 Elkies28.K28Z001.datum300 hm1) ⟨48717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum301 (mem243 Elkies28.K28Z001.datum301 hm2) ⟨48718, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141782

namespace Row141783
local instance : Fact (Nat.Prime 595411) := ⟨Elkies28.K28Z001.datum302.prime⟩
noncomputable def split : SplitData 595411 where
  t0 := Elkies28.K28Z001.datum302.translatedRoot
  t1 := Elkies28.K28Z001.datum303.translatedRoot
  t2 := Elkies28.K28Z001.datum304.translatedRoot
  exponent := Elkies28.K28Z001.datum302.exponent
  root0 := Elkies28.K28Z001.datum302.root
  root1 := Elkies28.K28Z001.datum303.root
  root2 := Elkies28.K28Z001.datum304.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141783)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48719, by decide⟩ ⟨48720, by decide⟩ ⟨48721, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141783) = [(48719, 2), (48720, 2), (48721, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum302 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum303 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum304 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum302 (mem243 Elkies28.K28Z001.datum302 hm0) ⟨48719, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum303 (mem243 Elkies28.K28Z001.datum303 hm1) ⟨48720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum304 (mem243 Elkies28.K28Z001.datum304 hm2) ⟨48721, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141783

namespace Row141784
local instance : Fact (Nat.Prime 595519) := ⟨Elkies28.K28Z001.datum309.prime⟩
noncomputable def split : SplitData 595519 where
  t0 := Elkies28.K28Z001.datum309.translatedRoot
  t1 := Elkies28.K28Z001.datum310.translatedRoot
  t2 := Elkies28.K28Z001.datum311.translatedRoot
  exponent := Elkies28.K28Z001.datum309.exponent
  root0 := Elkies28.K28Z001.datum309.root
  root1 := Elkies28.K28Z001.datum310.root
  root2 := Elkies28.K28Z001.datum311.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141784)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48726, by decide⟩ ⟨48727, by decide⟩ ⟨48728, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141784) = [(48726, 2), (48727, 2), (48728, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum309 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum310 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum311 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum309 (mem243 Elkies28.K28Z001.datum309 hm0) ⟨48726, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum310 (mem243 Elkies28.K28Z001.datum310 hm1) ⟨48727, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum311 (mem243 Elkies28.K28Z001.datum311 hm2) ⟨48728, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141784

namespace Row141785
local instance : Fact (Nat.Prime 595547) := ⟨Elkies28.K28Z001.datum312.prime⟩
noncomputable def split : SplitData 595547 where
  t0 := Elkies28.K28Z001.datum312.translatedRoot
  t1 := Elkies28.K28Z001.datum313.translatedRoot
  t2 := Elkies28.K28Z001.datum314.translatedRoot
  exponent := Elkies28.K28Z001.datum312.exponent
  root0 := Elkies28.K28Z001.datum312.root
  root1 := Elkies28.K28Z001.datum313.root
  root2 := Elkies28.K28Z001.datum314.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141785)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48729, by decide⟩ ⟨48730, by decide⟩ ⟨48731, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141785) = [(48729, 2), (48730, 2), (48731, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum312 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum313 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum314 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum312 (mem243 Elkies28.K28Z001.datum312 hm0) ⟨48729, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum313 (mem243 Elkies28.K28Z001.datum313 hm1) ⟨48730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum314 (mem243 Elkies28.K28Z001.datum314 hm2) ⟨48731, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141785

namespace Row141786
local instance : Fact (Nat.Prime 595613) := ⟨Elkies28.K28Z001.datum316.prime⟩
noncomputable def split : SplitData 595613 where
  t0 := Elkies28.K28Z001.datum316.translatedRoot
  t1 := Elkies28.K28Z001.datum317.translatedRoot
  t2 := Elkies28.K28Z001.datum318.translatedRoot
  exponent := Elkies28.K28Z001.datum316.exponent
  root0 := Elkies28.K28Z001.datum316.root
  root1 := Elkies28.K28Z001.datum317.root
  root2 := Elkies28.K28Z001.datum318.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141786)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48733, by decide⟩ ⟨48734, by decide⟩ ⟨48735, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141786) = [(48733, 2), (48734, 2), (48735, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum316 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum317 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum318 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum316 (mem243 Elkies28.K28Z001.datum316 hm0) ⟨48733, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum317 (mem243 Elkies28.K28Z001.datum317 hm1) ⟨48734, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum318 (mem243 Elkies28.K28Z001.datum318 hm2) ⟨48735, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141786

namespace Row141787
local instance : Fact (Nat.Prime 595801) := ⟨Elkies28.K28Z001.datum326.prime⟩
noncomputable def split : SplitData 595801 where
  t0 := Elkies28.K28Z001.datum326.translatedRoot
  t1 := Elkies28.K28Z001.datum327.translatedRoot
  t2 := Elkies28.K28Z001.datum328.translatedRoot
  exponent := Elkies28.K28Z001.datum326.exponent
  root0 := Elkies28.K28Z001.datum326.root
  root1 := Elkies28.K28Z001.datum327.root
  root2 := Elkies28.K28Z001.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141787)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48743, by decide⟩ ⟨48744, by decide⟩ ⟨48745, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141787) = [(48743, 2), (48744, 2), (48745, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum326 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum327 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum328 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum326 (mem243 Elkies28.K28Z001.datum326 hm0) ⟨48743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum327 (mem243 Elkies28.K28Z001.datum327 hm1) ⟨48744, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum328 (mem243 Elkies28.K28Z001.datum328 hm2) ⟨48745, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141787

namespace Row141788
local instance : Fact (Nat.Prime 595807) := ⟨Elkies28.K28Z001.datum329.prime⟩
noncomputable def split : SplitData 595807 where
  t0 := Elkies28.K28Z001.datum329.translatedRoot
  t1 := Elkies28.K28Z001.datum330.translatedRoot
  t2 := Elkies28.K28Z001.datum331.translatedRoot
  exponent := Elkies28.K28Z001.datum329.exponent
  root0 := Elkies28.K28Z001.datum329.root
  root1 := Elkies28.K28Z001.datum330.root
  root2 := Elkies28.K28Z001.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141788)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48746, by decide⟩ ⟨48747, by decide⟩ ⟨48748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141788) = [(48746, 2), (48747, 2), (48748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum329 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum330 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum331 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum329 (mem243 Elkies28.K28Z001.datum329 hm0) ⟨48746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum330 (mem243 Elkies28.K28Z001.datum330 hm1) ⟨48747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum331 (mem243 Elkies28.K28Z001.datum331 hm2) ⟨48748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141788

namespace Row141789
local instance : Fact (Nat.Prime 595939) := ⟨Elkies28.K28Z001.datum336.prime⟩
noncomputable def split : SplitData 595939 where
  t0 := Elkies28.K28Z001.datum336.translatedRoot
  t1 := Elkies28.K28Z001.datum337.translatedRoot
  t2 := Elkies28.K28Z001.datum338.translatedRoot
  exponent := Elkies28.K28Z001.datum336.exponent
  root0 := Elkies28.K28Z001.datum336.root
  root1 := Elkies28.K28Z001.datum337.root
  root2 := Elkies28.K28Z001.datum338.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141789)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48753, by decide⟩ ⟨48754, by decide⟩ ⟨48755, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141789) = [(48753, 2), (48754, 2), (48755, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum336 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum337 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum338 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum336 (mem243 Elkies28.K28Z001.datum336 hm0) ⟨48753, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum337 (mem243 Elkies28.K28Z001.datum337 hm1) ⟨48754, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum338 (mem243 Elkies28.K28Z001.datum338 hm2) ⟨48755, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141789

namespace Row141790
local instance : Fact (Nat.Prime 595967) := ⟨Elkies28.K28Z001.datum343.prime⟩
noncomputable def split : SplitData 595967 where
  t0 := Elkies28.K28Z001.datum343.translatedRoot
  t1 := Elkies28.K28Z001.datum344.translatedRoot
  t2 := Elkies28.K28Z001.datum345.translatedRoot
  exponent := Elkies28.K28Z001.datum343.exponent
  root0 := Elkies28.K28Z001.datum343.root
  root1 := Elkies28.K28Z001.datum344.root
  root2 := Elkies28.K28Z001.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141790)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48760, by decide⟩ ⟨48761, by decide⟩ ⟨48762, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141790) = [(48760, 2), (48761, 2), (48762, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum343 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum344 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum345 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum343 (mem243 Elkies28.K28Z001.datum343 hm0) ⟨48760, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum344 (mem243 Elkies28.K28Z001.datum344 hm1) ⟨48761, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum345 (mem243 Elkies28.K28Z001.datum345 hm2) ⟨48762, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141790

namespace Row141791
local instance : Fact (Nat.Prime 596021) := ⟨Elkies28.K28Z001.datum348.prime⟩
noncomputable def split : SplitData 596021 where
  t0 := Elkies28.K28Z001.datum348.translatedRoot
  t1 := Elkies28.K28Z001.datum349.translatedRoot
  t2 := Elkies28.K28Z001.datum350.translatedRoot
  exponent := Elkies28.K28Z001.datum348.exponent
  root0 := Elkies28.K28Z001.datum348.root
  root1 := Elkies28.K28Z001.datum349.root
  root2 := Elkies28.K28Z001.datum350.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141791)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48765, by decide⟩ ⟨48766, by decide⟩ ⟨48767, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141791) = [(48765, 2), (48766, 2), (48767, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum348 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum349 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum350 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum348 (mem243 Elkies28.K28Z001.datum348 hm0) ⟨48765, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum349 (mem243 Elkies28.K28Z001.datum349 hm1) ⟨48766, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum350 (mem243 Elkies28.K28Z001.datum350 hm2) ⟨48767, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141791

namespace Row141792
local instance : Fact (Nat.Prime 596047) := ⟨Elkies28.K28Z001.datum352.prime⟩
noncomputable def split : SplitData 596047 where
  t0 := Elkies28.K28Z001.datum352.translatedRoot
  t1 := Elkies28.K28Z001.datum353.translatedRoot
  t2 := Elkies28.K28Z001.datum354.translatedRoot
  exponent := Elkies28.K28Z001.datum352.exponent
  root0 := Elkies28.K28Z001.datum352.root
  root1 := Elkies28.K28Z001.datum353.root
  root2 := Elkies28.K28Z001.datum354.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141792)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48769, by decide⟩ ⟨48770, by decide⟩ ⟨48771, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141792) = [(48769, 2), (48770, 2), (48771, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum352 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum353 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum354 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum352 (mem243 Elkies28.K28Z001.datum352 hm0) ⟨48769, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum353 (mem243 Elkies28.K28Z001.datum353 hm1) ⟨48770, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum354 (mem243 Elkies28.K28Z001.datum354 hm2) ⟨48771, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141792

namespace Row141793
local instance : Fact (Nat.Prime 596143) := ⟨Elkies28.K28Z001.datum359.prime⟩
noncomputable def split : SplitData 596143 where
  t0 := Elkies28.K28Z001.datum359.translatedRoot
  t1 := Elkies28.K28Z001.datum360.translatedRoot
  t2 := Elkies28.K28Z001.datum361.translatedRoot
  exponent := Elkies28.K28Z001.datum359.exponent
  root0 := Elkies28.K28Z001.datum359.root
  root1 := Elkies28.K28Z001.datum360.root
  root2 := Elkies28.K28Z001.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141793)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48776, by decide⟩ ⟨48777, by decide⟩ ⟨48778, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141793) = [(48776, 2), (48777, 2), (48778, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum359 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum360 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum361 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum359 (mem243 Elkies28.K28Z001.datum359 hm0) ⟨48776, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum360 (mem243 Elkies28.K28Z001.datum360 hm1) ⟨48777, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum361 (mem243 Elkies28.K28Z001.datum361 hm2) ⟨48778, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141793

namespace Row141794
local instance : Fact (Nat.Prime 596147) := ⟨Elkies28.K28Z001.datum362.prime⟩
noncomputable def split : SplitData 596147 where
  t0 := Elkies28.K28Z001.datum362.translatedRoot
  t1 := Elkies28.K28Z001.datum363.translatedRoot
  t2 := Elkies28.K28Z001.datum364.translatedRoot
  exponent := Elkies28.K28Z001.datum362.exponent
  root0 := Elkies28.K28Z001.datum362.root
  root1 := Elkies28.K28Z001.datum363.root
  root2 := Elkies28.K28Z001.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141794)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48779, by decide⟩ ⟨48780, by decide⟩ ⟨48781, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141794) = [(48779, 2), (48780, 2), (48781, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum362 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum363 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum364 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum362 (mem243 Elkies28.K28Z001.datum362 hm0) ⟨48779, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum363 (mem243 Elkies28.K28Z001.datum363 hm1) ⟨48780, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum364 (mem243 Elkies28.K28Z001.datum364 hm2) ⟨48781, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141794

namespace Row141795
local instance : Fact (Nat.Prime 596209) := ⟨Elkies28.K28Z001.datum367.prime⟩
noncomputable def split : SplitData 596209 where
  t0 := Elkies28.K28Z001.datum367.translatedRoot
  t1 := Elkies28.K28Z001.datum368.translatedRoot
  t2 := Elkies28.K28Z001.datum369.translatedRoot
  exponent := Elkies28.K28Z001.datum367.exponent
  root0 := Elkies28.K28Z001.datum367.root
  root1 := Elkies28.K28Z001.datum368.root
  root2 := Elkies28.K28Z001.datum369.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141795)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48784, by decide⟩ ⟨48785, by decide⟩ ⟨48786, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141795) = [(48784, 2), (48785, 2), (48786, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum367 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum368 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum369 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum367 (mem243 Elkies28.K28Z001.datum367 hm0) ⟨48784, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum368 (mem243 Elkies28.K28Z001.datum368 hm1) ⟨48785, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum369 (mem243 Elkies28.K28Z001.datum369 hm2) ⟨48786, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141795

namespace Row141796
local instance : Fact (Nat.Prime 596341) := ⟨Elkies28.K28Z001.datum375.prime⟩
noncomputable def split : SplitData 596341 where
  t0 := Elkies28.K28Z001.datum375.translatedRoot
  t1 := Elkies28.K28Z001.datum376.translatedRoot
  t2 := Elkies28.K28Z001.datum377.translatedRoot
  exponent := Elkies28.K28Z001.datum375.exponent
  root0 := Elkies28.K28Z001.datum375.root
  root1 := Elkies28.K28Z001.datum376.root
  root2 := Elkies28.K28Z001.datum377.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141796)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48792, by decide⟩ ⟨48793, by decide⟩ ⟨48794, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141796) = [(48792, 2), (48793, 2), (48794, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum375 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum376 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum377 ∈ Elkies28.K28C243.rawData := by simp [Elkies28.K28C243.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum375 (mem243 Elkies28.K28Z001.datum375 hm0) ⟨48792, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum376 (mem243 Elkies28.K28Z001.datum376 hm1) ⟨48793, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum377 (mem243 Elkies28.K28Z001.datum377 hm2) ⟨48794, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141796

namespace Row141797
local instance : Fact (Nat.Prime 596573) := ⟨Elkies28.K28Z001.datum384.prime⟩
noncomputable def split : SplitData 596573 where
  t0 := Elkies28.K28Z001.datum384.translatedRoot
  t1 := Elkies28.K28Z001.datum385.translatedRoot
  t2 := Elkies28.K28Z001.datum386.translatedRoot
  exponent := Elkies28.K28Z001.datum384.exponent
  root0 := Elkies28.K28Z001.datum384.root
  root1 := Elkies28.K28Z001.datum385.root
  root2 := Elkies28.K28Z001.datum386.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141797)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48801, by decide⟩ ⟨48802, by decide⟩ ⟨48803, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141797) = [(48801, 2), (48802, 2), (48803, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum384 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum385 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum386 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum384 (mem244 Elkies28.K28Z001.datum384 hm0) ⟨48801, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum385 (mem244 Elkies28.K28Z001.datum385 hm1) ⟨48802, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum386 (mem244 Elkies28.K28Z001.datum386 hm2) ⟨48803, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141797

namespace Row141798
local instance : Fact (Nat.Prime 596611) := ⟨Elkies28.K28Z001.datum389.prime⟩
noncomputable def split : SplitData 596611 where
  t0 := Elkies28.K28Z001.datum389.translatedRoot
  t1 := Elkies28.K28Z001.datum390.translatedRoot
  t2 := Elkies28.K28Z001.datum391.translatedRoot
  exponent := Elkies28.K28Z001.datum389.exponent
  root0 := Elkies28.K28Z001.datum389.root
  root1 := Elkies28.K28Z001.datum390.root
  root2 := Elkies28.K28Z001.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141798)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48806, by decide⟩ ⟨48807, by decide⟩ ⟨48808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141798) = [(48806, 2), (48807, 2), (48808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum389 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum390 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum391 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum389 (mem244 Elkies28.K28Z001.datum389 hm0) ⟨48806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum390 (mem244 Elkies28.K28Z001.datum390 hm1) ⟨48807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum391 (mem244 Elkies28.K28Z001.datum391 hm2) ⟨48808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141798

namespace Row141799
local instance : Fact (Nat.Prime 596663) := ⟨Elkies28.K28Z001.datum392.prime⟩
noncomputable def split : SplitData 596663 where
  t0 := Elkies28.K28Z001.datum392.translatedRoot
  t1 := Elkies28.K28Z001.datum393.translatedRoot
  t2 := Elkies28.K28Z001.datum394.translatedRoot
  exponent := Elkies28.K28Z001.datum392.exponent
  root0 := Elkies28.K28Z001.datum392.root
  root1 := Elkies28.K28Z001.datum393.root
  root2 := Elkies28.K28Z001.datum394.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141799)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48809, by decide⟩ ⟨48810, by decide⟩ ⟨48811, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141799) = [(48809, 2), (48810, 2), (48811, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum392 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum393 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum394 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum392 (mem244 Elkies28.K28Z001.datum392 hm0) ⟨48809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum393 (mem244 Elkies28.K28Z001.datum393 hm1) ⟨48810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum394 (mem244 Elkies28.K28Z001.datum394 hm2) ⟨48811, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141799

namespace Row141800
local instance : Fact (Nat.Prime 596707) := ⟨Elkies28.K28Z001.datum397.prime⟩
noncomputable def split : SplitData 596707 where
  t0 := Elkies28.K28Z001.datum397.translatedRoot
  t1 := Elkies28.K28Z001.datum398.translatedRoot
  t2 := Elkies28.K28Z001.datum399.translatedRoot
  exponent := Elkies28.K28Z001.datum397.exponent
  root0 := Elkies28.K28Z001.datum397.root
  root1 := Elkies28.K28Z001.datum398.root
  root2 := Elkies28.K28Z001.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141800)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48814, by decide⟩ ⟨48815, by decide⟩ ⟨48816, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141800) = [(48814, 2), (48815, 2), (48816, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum397 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum398 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum399 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum397 (mem244 Elkies28.K28Z001.datum397 hm0) ⟨48814, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum398 (mem244 Elkies28.K28Z001.datum398 hm1) ⟨48815, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum399 (mem244 Elkies28.K28Z001.datum399 hm2) ⟨48816, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141800

namespace Row141801
local instance : Fact (Nat.Prime 596737) := ⟨Elkies28.K28Z001.datum400.prime⟩
noncomputable def split : SplitData 596737 where
  t0 := Elkies28.K28Z001.datum400.translatedRoot
  t1 := Elkies28.K28Z001.datum401.translatedRoot
  t2 := Elkies28.K28Z001.datum402.translatedRoot
  exponent := Elkies28.K28Z001.datum400.exponent
  root0 := Elkies28.K28Z001.datum400.root
  root1 := Elkies28.K28Z001.datum401.root
  root2 := Elkies28.K28Z001.datum402.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141801)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48817, by decide⟩ ⟨48818, by decide⟩ ⟨48819, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141801) = [(48817, 2), (48818, 2), (48819, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum400 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum401 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum402 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum400 (mem244 Elkies28.K28Z001.datum400 hm0) ⟨48817, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum401 (mem244 Elkies28.K28Z001.datum401 hm1) ⟨48818, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum402 (mem244 Elkies28.K28Z001.datum402 hm2) ⟨48819, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141801

namespace Row141802
local instance : Fact (Nat.Prime 596851) := ⟨Elkies28.K28Z001.datum409.prime⟩
noncomputable def split : SplitData 596851 where
  t0 := Elkies28.K28Z001.datum409.translatedRoot
  t1 := Elkies28.K28Z001.datum410.translatedRoot
  t2 := Elkies28.K28Z001.datum411.translatedRoot
  exponent := Elkies28.K28Z001.datum409.exponent
  root0 := Elkies28.K28Z001.datum409.root
  root1 := Elkies28.K28Z001.datum410.root
  root2 := Elkies28.K28Z001.datum411.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141802)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48826, by decide⟩ ⟨48827, by decide⟩ ⟨48828, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141802) = [(48826, 2), (48827, 2), (48828, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum409 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum410 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum411 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum409 (mem244 Elkies28.K28Z001.datum409 hm0) ⟨48826, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum410 (mem244 Elkies28.K28Z001.datum410 hm1) ⟨48827, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum411 (mem244 Elkies28.K28Z001.datum411 hm2) ⟨48828, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141802

namespace Row141803
local instance : Fact (Nat.Prime 596927) := ⟨Elkies28.K28Z001.datum416.prime⟩
noncomputable def split : SplitData 596927 where
  t0 := Elkies28.K28Z001.datum416.translatedRoot
  t1 := Elkies28.K28Z001.datum417.translatedRoot
  t2 := Elkies28.K28Z001.datum418.translatedRoot
  exponent := Elkies28.K28Z001.datum416.exponent
  root0 := Elkies28.K28Z001.datum416.root
  root1 := Elkies28.K28Z001.datum417.root
  root2 := Elkies28.K28Z001.datum418.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141803)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48833, by decide⟩ ⟨48834, by decide⟩ ⟨48835, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141803) = [(48833, 2), (48834, 2), (48835, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum416 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum417 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum418 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum416 (mem244 Elkies28.K28Z001.datum416 hm0) ⟨48833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum417 (mem244 Elkies28.K28Z001.datum417 hm1) ⟨48834, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum418 (mem244 Elkies28.K28Z001.datum418 hm2) ⟨48835, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141803

namespace Row141804
local instance : Fact (Nat.Prime 597031) := ⟨Elkies28.K28Z001.datum424.prime⟩
noncomputable def split : SplitData 597031 where
  t0 := Elkies28.K28Z001.datum424.translatedRoot
  t1 := Elkies28.K28Z001.datum425.translatedRoot
  t2 := Elkies28.K28Z001.datum426.translatedRoot
  exponent := Elkies28.K28Z001.datum424.exponent
  root0 := Elkies28.K28Z001.datum424.root
  root1 := Elkies28.K28Z001.datum425.root
  root2 := Elkies28.K28Z001.datum426.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141804)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48841, by decide⟩ ⟨48842, by decide⟩ ⟨48843, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141804) = [(48841, 2), (48842, 2), (48843, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum424 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum425 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum426 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum424 (mem244 Elkies28.K28Z001.datum424 hm0) ⟨48841, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum425 (mem244 Elkies28.K28Z001.datum425 hm1) ⟨48842, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum426 (mem244 Elkies28.K28Z001.datum426 hm2) ⟨48843, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141804

namespace Row141805
local instance : Fact (Nat.Prime 597049) := ⟨Elkies28.K28Z001.datum427.prime⟩
noncomputable def split : SplitData 597049 where
  t0 := Elkies28.K28Z001.datum427.translatedRoot
  t1 := Elkies28.K28Z001.datum428.translatedRoot
  t2 := Elkies28.K28Z001.datum429.translatedRoot
  exponent := Elkies28.K28Z001.datum427.exponent
  root0 := Elkies28.K28Z001.datum427.root
  root1 := Elkies28.K28Z001.datum428.root
  root2 := Elkies28.K28Z001.datum429.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141805)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48844, by decide⟩ ⟨48845, by decide⟩ ⟨48846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141805) = [(48844, 2), (48845, 2), (48846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum427 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum428 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum429 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum427 (mem244 Elkies28.K28Z001.datum427 hm0) ⟨48844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum428 (mem244 Elkies28.K28Z001.datum428 hm1) ⟨48845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum429 (mem244 Elkies28.K28Z001.datum429 hm2) ⟨48846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141805

namespace Row141806
local instance : Fact (Nat.Prime 597383) := ⟨Elkies28.K28Z001.datum441.prime⟩
noncomputable def split : SplitData 597383 where
  t0 := Elkies28.K28Z001.datum441.translatedRoot
  t1 := Elkies28.K28Z001.datum442.translatedRoot
  t2 := Elkies28.K28Z001.datum443.translatedRoot
  exponent := Elkies28.K28Z001.datum441.exponent
  root0 := Elkies28.K28Z001.datum441.root
  root1 := Elkies28.K28Z001.datum442.root
  root2 := Elkies28.K28Z001.datum443.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141806)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48858, by decide⟩ ⟨48859, by decide⟩ ⟨48860, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141806) = [(48858, 2), (48859, 2), (48860, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum441 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum442 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum443 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum441 (mem244 Elkies28.K28Z001.datum441 hm0) ⟨48858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum442 (mem244 Elkies28.K28Z001.datum442 hm1) ⟨48859, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum443 (mem244 Elkies28.K28Z001.datum443 hm2) ⟨48860, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141806

namespace Row141807
local instance : Fact (Nat.Prime 597407) := ⟨Elkies28.K28Z001.datum446.prime⟩
noncomputable def split : SplitData 597407 where
  t0 := Elkies28.K28Z001.datum446.translatedRoot
  t1 := Elkies28.K28Z001.datum447.translatedRoot
  t2 := Elkies28.K28Z001.datum448.translatedRoot
  exponent := Elkies28.K28Z001.datum446.exponent
  root0 := Elkies28.K28Z001.datum446.root
  root1 := Elkies28.K28Z001.datum447.root
  root2 := Elkies28.K28Z001.datum448.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141807)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48863, by decide⟩ ⟨48864, by decide⟩ ⟨48865, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141807) = [(48863, 2), (48864, 2), (48865, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum446 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum447 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum448 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum446 (mem244 Elkies28.K28Z001.datum446 hm0) ⟨48863, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum447 (mem244 Elkies28.K28Z001.datum447 hm1) ⟨48864, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum448 (mem244 Elkies28.K28Z001.datum448 hm2) ⟨48865, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141807

namespace Row141808
local instance : Fact (Nat.Prime 597497) := ⟨Elkies28.K28Z001.datum452.prime⟩
noncomputable def split : SplitData 597497 where
  t0 := Elkies28.K28Z001.datum452.translatedRoot
  t1 := Elkies28.K28Z001.datum453.translatedRoot
  t2 := Elkies28.K28Z001.datum454.translatedRoot
  exponent := Elkies28.K28Z001.datum452.exponent
  root0 := Elkies28.K28Z001.datum452.root
  root1 := Elkies28.K28Z001.datum453.root
  root2 := Elkies28.K28Z001.datum454.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141808)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48869, by decide⟩ ⟨48870, by decide⟩ ⟨48871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141808) = [(48869, 2), (48870, 2), (48871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum452 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum453 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum454 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum452 (mem244 Elkies28.K28Z001.datum452 hm0) ⟨48869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum453 (mem244 Elkies28.K28Z001.datum453 hm1) ⟨48870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum454 (mem244 Elkies28.K28Z001.datum454 hm2) ⟨48871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141808

namespace Row141809
local instance : Fact (Nat.Prime 597559) := ⟨Elkies28.K28Z001.datum457.prime⟩
noncomputable def split : SplitData 597559 where
  t0 := Elkies28.K28Z001.datum457.translatedRoot
  t1 := Elkies28.K28Z001.datum458.translatedRoot
  t2 := Elkies28.K28Z001.datum459.translatedRoot
  exponent := Elkies28.K28Z001.datum457.exponent
  root0 := Elkies28.K28Z001.datum457.root
  root1 := Elkies28.K28Z001.datum458.root
  root2 := Elkies28.K28Z001.datum459.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141809)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48874, by decide⟩ ⟨48875, by decide⟩ ⟨48876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141809) = [(48874, 2), (48875, 2), (48876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum457 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum458 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum459 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum457 (mem244 Elkies28.K28Z001.datum457 hm0) ⟨48874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum458 (mem244 Elkies28.K28Z001.datum458 hm1) ⟨48875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum459 (mem244 Elkies28.K28Z001.datum459 hm2) ⟨48876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141809

namespace Row141810
local instance : Fact (Nat.Prime 597673) := ⟨Elkies28.K28Z001.datum466.prime⟩
noncomputable def split : SplitData 597673 where
  t0 := Elkies28.K28Z001.datum466.translatedRoot
  t1 := Elkies28.K28Z001.datum467.translatedRoot
  t2 := Elkies28.K28Z001.datum468.translatedRoot
  exponent := Elkies28.K28Z001.datum466.exponent
  root0 := Elkies28.K28Z001.datum466.root
  root1 := Elkies28.K28Z001.datum467.root
  root2 := Elkies28.K28Z001.datum468.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141810)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48883, by decide⟩ ⟨48884, by decide⟩ ⟨48885, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141810) = [(48883, 2), (48884, 2), (48885, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum466 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum467 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum468 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum466 (mem244 Elkies28.K28Z001.datum466 hm0) ⟨48883, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum467 (mem244 Elkies28.K28Z001.datum467 hm1) ⟨48884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum468 (mem244 Elkies28.K28Z001.datum468 hm2) ⟨48885, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141810

namespace Row141811
local instance : Fact (Nat.Prime 597677) := ⟨Elkies28.K28Z001.datum469.prime⟩
noncomputable def split : SplitData 597677 where
  t0 := Elkies28.K28Z001.datum469.translatedRoot
  t1 := Elkies28.K28Z001.datum470.translatedRoot
  t2 := Elkies28.K28Z001.datum471.translatedRoot
  exponent := Elkies28.K28Z001.datum469.exponent
  root0 := Elkies28.K28Z001.datum469.root
  root1 := Elkies28.K28Z001.datum470.root
  root2 := Elkies28.K28Z001.datum471.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141811)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48886, by decide⟩ ⟨48887, by decide⟩ ⟨48888, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141811) = [(48886, 2), (48887, 2), (48888, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum469 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum470 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum471 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum469 (mem244 Elkies28.K28Z001.datum469 hm0) ⟨48886, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum470 (mem244 Elkies28.K28Z001.datum470 hm1) ⟨48887, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum471 (mem244 Elkies28.K28Z001.datum471 hm2) ⟨48888, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141811

namespace Row141812
local instance : Fact (Nat.Prime 597769) := ⟨Elkies28.K28Z001.datum476.prime⟩
noncomputable def split : SplitData 597769 where
  t0 := Elkies28.K28Z001.datum476.translatedRoot
  t1 := Elkies28.K28Z001.datum477.translatedRoot
  t2 := Elkies28.K28Z001.datum478.translatedRoot
  exponent := Elkies28.K28Z001.datum476.exponent
  root0 := Elkies28.K28Z001.datum476.root
  root1 := Elkies28.K28Z001.datum477.root
  root2 := Elkies28.K28Z001.datum478.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141812)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48893, by decide⟩ ⟨48894, by decide⟩ ⟨48895, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141812) = [(48893, 2), (48894, 2), (48895, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum476 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum477 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum478 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum476 (mem244 Elkies28.K28Z001.datum476 hm0) ⟨48893, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum477 (mem244 Elkies28.K28Z001.datum477 hm1) ⟨48894, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum478 (mem244 Elkies28.K28Z001.datum478 hm2) ⟨48895, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141812

namespace Row141813
local instance : Fact (Nat.Prime 598079) := ⟨Elkies28.K28Z001.datum487.prime⟩
noncomputable def split : SplitData 598079 where
  t0 := Elkies28.K28Z001.datum487.translatedRoot
  t1 := Elkies28.K28Z001.datum488.translatedRoot
  t2 := Elkies28.K28Z001.datum489.translatedRoot
  exponent := Elkies28.K28Z001.datum487.exponent
  root0 := Elkies28.K28Z001.datum487.root
  root1 := Elkies28.K28Z001.datum488.root
  root2 := Elkies28.K28Z001.datum489.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141813)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48904, by decide⟩ ⟨48905, by decide⟩ ⟨48906, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141813) = [(48904, 2), (48905, 2), (48906, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum487 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum488 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum489 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum487 (mem244 Elkies28.K28Z001.datum487 hm0) ⟨48904, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum488 (mem244 Elkies28.K28Z001.datum488 hm1) ⟨48905, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum489 (mem244 Elkies28.K28Z001.datum489 hm2) ⟨48906, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141813

namespace Row141814
local instance : Fact (Nat.Prime 598229) := ⟨Elkies28.K28Z001.datum494.prime⟩
noncomputable def split : SplitData 598229 where
  t0 := Elkies28.K28Z001.datum494.translatedRoot
  t1 := Elkies28.K28Z001.datum495.translatedRoot
  t2 := Elkies28.K28Z001.datum496.translatedRoot
  exponent := Elkies28.K28Z001.datum494.exponent
  root0 := Elkies28.K28Z001.datum494.root
  root1 := Elkies28.K28Z001.datum495.root
  root2 := Elkies28.K28Z001.datum496.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141814)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48911, by decide⟩ ⟨48912, by decide⟩ ⟨48913, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141814) = [(48911, 2), (48912, 2), (48913, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum494 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum495 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum496 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum494 (mem244 Elkies28.K28Z001.datum494 hm0) ⟨48911, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum495 (mem244 Elkies28.K28Z001.datum495 hm1) ⟨48912, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum496 (mem244 Elkies28.K28Z001.datum496 hm2) ⟨48913, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141814

namespace Row141815
local instance : Fact (Nat.Prime 598427) := ⟨Elkies28.K28Z001.datum502.prime⟩
noncomputable def split : SplitData 598427 where
  t0 := Elkies28.K28Z001.datum502.translatedRoot
  t1 := Elkies28.K28Z001.datum503.translatedRoot
  t2 := Elkies28.K28Z001.datum504.translatedRoot
  exponent := Elkies28.K28Z001.datum502.exponent
  root0 := Elkies28.K28Z001.datum502.root
  root1 := Elkies28.K28Z001.datum503.root
  root2 := Elkies28.K28Z001.datum504.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141815)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48919, by decide⟩ ⟨48920, by decide⟩ ⟨48921, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141815) = [(48919, 2), (48920, 2), (48921, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum502 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum503 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum504 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum502 (mem244 Elkies28.K28Z001.datum502 hm0) ⟨48919, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum503 (mem244 Elkies28.K28Z001.datum503 hm1) ⟨48920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum504 (mem244 Elkies28.K28Z001.datum504 hm2) ⟨48921, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141815

namespace Row141816
local instance : Fact (Nat.Prime 598487) := ⟨Elkies28.K28Z001.datum508.prime⟩
noncomputable def split : SplitData 598487 where
  t0 := Elkies28.K28Z001.datum508.translatedRoot
  t1 := Elkies28.K28Z001.datum509.translatedRoot
  t2 := Elkies28.K28Z001.datum510.translatedRoot
  exponent := Elkies28.K28Z001.datum508.exponent
  root0 := Elkies28.K28Z001.datum508.root
  root1 := Elkies28.K28Z001.datum509.root
  root2 := Elkies28.K28Z001.datum510.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141816)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48925, by decide⟩ ⟨48926, by decide⟩ ⟨48927, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141816) = [(48925, 2), (48926, 2), (48927, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum508 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum509 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum510 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum508 (mem244 Elkies28.K28Z001.datum508 hm0) ⟨48925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum509 (mem244 Elkies28.K28Z001.datum509 hm1) ⟨48926, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum510 (mem244 Elkies28.K28Z001.datum510 hm2) ⟨48927, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141816

namespace Row141817
local instance : Fact (Nat.Prime 598489) := ⟨Elkies28.K28Z001.datum511.prime⟩
noncomputable def split : SplitData 598489 where
  t0 := Elkies28.K28Z001.datum511.translatedRoot
  t1 := Elkies28.K28Z001.datum512.translatedRoot
  t2 := Elkies28.K28Z001.datum513.translatedRoot
  exponent := Elkies28.K28Z001.datum511.exponent
  root0 := Elkies28.K28Z001.datum511.root
  root1 := Elkies28.K28Z001.datum512.root
  root2 := Elkies28.K28Z001.datum513.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141817)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48928, by decide⟩ ⟨48929, by decide⟩ ⟨48930, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141817) = [(48928, 2), (48929, 2), (48930, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum511 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum512 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum513 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum511 (mem244 Elkies28.K28Z001.datum511 hm0) ⟨48928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum512 (mem244 Elkies28.K28Z001.datum512 hm1) ⟨48929, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum513 (mem244 Elkies28.K28Z001.datum513 hm2) ⟨48930, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141817

namespace Row141818
local instance : Fact (Nat.Prime 598649) := ⟨Elkies28.K28Z001.datum517.prime⟩
noncomputable def split : SplitData 598649 where
  t0 := Elkies28.K28Z001.datum517.translatedRoot
  t1 := Elkies28.K28Z001.datum518.translatedRoot
  t2 := Elkies28.K28Z001.datum519.translatedRoot
  exponent := Elkies28.K28Z001.datum517.exponent
  root0 := Elkies28.K28Z001.datum517.root
  root1 := Elkies28.K28Z001.datum518.root
  root2 := Elkies28.K28Z001.datum519.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141818)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48934, by decide⟩ ⟨48935, by decide⟩ ⟨48936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141818) = [(48934, 2), (48935, 2), (48936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum517 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum518 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum519 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum517 (mem244 Elkies28.K28Z001.datum517 hm0) ⟨48934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum518 (mem244 Elkies28.K28Z001.datum518 hm1) ⟨48935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum519 (mem244 Elkies28.K28Z001.datum519 hm2) ⟨48936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141818

namespace Row141819
local instance : Fact (Nat.Prime 598721) := ⟨Elkies28.K28Z001.datum523.prime⟩
noncomputable def split : SplitData 598721 where
  t0 := Elkies28.K28Z001.datum523.translatedRoot
  t1 := Elkies28.K28Z001.datum524.translatedRoot
  t2 := Elkies28.K28Z001.datum525.translatedRoot
  exponent := Elkies28.K28Z001.datum523.exponent
  root0 := Elkies28.K28Z001.datum523.root
  root1 := Elkies28.K28Z001.datum524.root
  root2 := Elkies28.K28Z001.datum525.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141819)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48940, by decide⟩ ⟨48941, by decide⟩ ⟨48942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141819) = [(48940, 2), (48941, 2), (48942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum523 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum524 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum525 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum523 (mem244 Elkies28.K28Z001.datum523 hm0) ⟨48940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum524 (mem244 Elkies28.K28Z001.datum524 hm1) ⟨48941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum525 (mem244 Elkies28.K28Z001.datum525 hm2) ⟨48942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141819

namespace Row141820
local instance : Fact (Nat.Prime 598789) := ⟨Elkies28.K28Z001.datum529.prime⟩
noncomputable def split : SplitData 598789 where
  t0 := Elkies28.K28Z001.datum529.translatedRoot
  t1 := Elkies28.K28Z001.datum530.translatedRoot
  t2 := Elkies28.K28Z001.datum531.translatedRoot
  exponent := Elkies28.K28Z001.datum529.exponent
  root0 := Elkies28.K28Z001.datum529.root
  root1 := Elkies28.K28Z001.datum530.root
  root2 := Elkies28.K28Z001.datum531.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141820)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48946, by decide⟩ ⟨48947, by decide⟩ ⟨48948, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141820) = [(48946, 2), (48947, 2), (48948, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum529 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum530 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum531 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum529 (mem244 Elkies28.K28Z001.datum529 hm0) ⟨48946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum530 (mem244 Elkies28.K28Z001.datum530 hm1) ⟨48947, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum531 (mem244 Elkies28.K28Z001.datum531 hm2) ⟨48948, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141820

namespace Row141821
local instance : Fact (Nat.Prime 598817) := ⟨Elkies28.K28Z001.datum532.prime⟩
noncomputable def split : SplitData 598817 where
  t0 := Elkies28.K28Z001.datum532.translatedRoot
  t1 := Elkies28.K28Z001.datum533.translatedRoot
  t2 := Elkies28.K28Z001.datum534.translatedRoot
  exponent := Elkies28.K28Z001.datum532.exponent
  root0 := Elkies28.K28Z001.datum532.root
  root1 := Elkies28.K28Z001.datum533.root
  root2 := Elkies28.K28Z001.datum534.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141821)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48949, by decide⟩ ⟨48950, by decide⟩ ⟨48951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141821) = [(48949, 2), (48950, 2), (48951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum532 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum533 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum534 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum532 (mem244 Elkies28.K28Z001.datum532 hm0) ⟨48949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum533 (mem244 Elkies28.K28Z001.datum533 hm1) ⟨48950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum534 (mem244 Elkies28.K28Z001.datum534 hm2) ⟨48951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141821

namespace Row141822
local instance : Fact (Nat.Prime 598841) := ⟨Elkies28.K28Z001.datum535.prime⟩
noncomputable def split : SplitData 598841 where
  t0 := Elkies28.K28Z001.datum535.translatedRoot
  t1 := Elkies28.K28Z001.datum536.translatedRoot
  t2 := Elkies28.K28Z001.datum537.translatedRoot
  exponent := Elkies28.K28Z001.datum535.exponent
  root0 := Elkies28.K28Z001.datum535.root
  root1 := Elkies28.K28Z001.datum536.root
  root2 := Elkies28.K28Z001.datum537.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141822)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48952, by decide⟩ ⟨48953, by decide⟩ ⟨48954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141822) = [(48952, 2), (48953, 2), (48954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum535 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum536 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum537 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum535 (mem244 Elkies28.K28Z001.datum535 hm0) ⟨48952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum536 (mem244 Elkies28.K28Z001.datum536 hm1) ⟨48953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum537 (mem244 Elkies28.K28Z001.datum537 hm2) ⟨48954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141822

namespace Row141823
local instance : Fact (Nat.Prime 598853) := ⟨Elkies28.K28Z001.datum538.prime⟩
noncomputable def split : SplitData 598853 where
  t0 := Elkies28.K28Z001.datum538.translatedRoot
  t1 := Elkies28.K28Z001.datum539.translatedRoot
  t2 := Elkies28.K28Z001.datum540.translatedRoot
  exponent := Elkies28.K28Z001.datum538.exponent
  root0 := Elkies28.K28Z001.datum538.root
  root1 := Elkies28.K28Z001.datum539.root
  root2 := Elkies28.K28Z001.datum540.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141823)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48955, by decide⟩ ⟨48956, by decide⟩ ⟨48957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141823) = [(48955, 2), (48956, 2), (48957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum538 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum539 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum540 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum538 (mem244 Elkies28.K28Z001.datum538 hm0) ⟨48955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum539 (mem244 Elkies28.K28Z001.datum539 hm1) ⟨48956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum540 (mem244 Elkies28.K28Z001.datum540 hm2) ⟨48957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141823

namespace Row141824
local instance : Fact (Nat.Prime 598891) := ⟨Elkies28.K28Z001.datum541.prime⟩
noncomputable def split : SplitData 598891 where
  t0 := Elkies28.K28Z001.datum541.translatedRoot
  t1 := Elkies28.K28Z001.datum542.translatedRoot
  t2 := Elkies28.K28Z001.datum543.translatedRoot
  exponent := Elkies28.K28Z001.datum541.exponent
  root0 := Elkies28.K28Z001.datum541.root
  root1 := Elkies28.K28Z001.datum542.root
  root2 := Elkies28.K28Z001.datum543.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141824)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48958, by decide⟩ ⟨48959, by decide⟩ ⟨48960, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141824) = [(48958, 2), (48959, 2), (48960, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum541 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum542 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum543 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum541 (mem244 Elkies28.K28Z001.datum541 hm0) ⟨48958, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum542 (mem244 Elkies28.K28Z001.datum542 hm1) ⟨48959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum543 (mem244 Elkies28.K28Z001.datum543 hm2) ⟨48960, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141824

namespace Row141825
local instance : Fact (Nat.Prime 599149) := ⟨Elkies28.K28Z001.datum555.prime⟩
noncomputable def split : SplitData 599149 where
  t0 := Elkies28.K28Z001.datum555.translatedRoot
  t1 := Elkies28.K28Z001.datum556.translatedRoot
  t2 := Elkies28.K28Z001.datum557.translatedRoot
  exponent := Elkies28.K28Z001.datum555.exponent
  root0 := Elkies28.K28Z001.datum555.root
  root1 := Elkies28.K28Z001.datum556.root
  root2 := Elkies28.K28Z001.datum557.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141825)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48972, by decide⟩ ⟨48973, by decide⟩ ⟨48974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141825) = [(48972, 2), (48973, 2), (48974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum555 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum556 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum557 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum555 (mem244 Elkies28.K28Z001.datum555 hm0) ⟨48972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum556 (mem244 Elkies28.K28Z001.datum556 hm1) ⟨48973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum557 (mem244 Elkies28.K28Z001.datum557 hm2) ⟨48974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141825

namespace Row141826
local instance : Fact (Nat.Prime 599213) := ⟨Elkies28.K28Z001.datum559.prime⟩
noncomputable def split : SplitData 599213 where
  t0 := Elkies28.K28Z001.datum559.translatedRoot
  t1 := Elkies28.K28Z001.datum560.translatedRoot
  t2 := Elkies28.K28Z001.datum561.translatedRoot
  exponent := Elkies28.K28Z001.datum559.exponent
  root0 := Elkies28.K28Z001.datum559.root
  root1 := Elkies28.K28Z001.datum560.root
  root2 := Elkies28.K28Z001.datum561.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141826)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48976, by decide⟩ ⟨48977, by decide⟩ ⟨48978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141826) = [(48976, 2), (48977, 2), (48978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum559 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum560 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum561 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum559 (mem244 Elkies28.K28Z001.datum559 hm0) ⟨48976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum560 (mem244 Elkies28.K28Z001.datum560 hm1) ⟨48977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum561 (mem244 Elkies28.K28Z001.datum561 hm2) ⟨48978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141826

namespace Row141827
local instance : Fact (Nat.Prime 599231) := ⟨Elkies28.K28Z001.datum562.prime⟩
noncomputable def split : SplitData 599231 where
  t0 := Elkies28.K28Z001.datum562.translatedRoot
  t1 := Elkies28.K28Z001.datum563.translatedRoot
  t2 := Elkies28.K28Z001.datum564.translatedRoot
  exponent := Elkies28.K28Z001.datum562.exponent
  root0 := Elkies28.K28Z001.datum562.root
  root1 := Elkies28.K28Z001.datum563.root
  root2 := Elkies28.K28Z001.datum564.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141827)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48979, by decide⟩ ⟨48980, by decide⟩ ⟨48981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141827) = [(48979, 2), (48980, 2), (48981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum562 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum563 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum564 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum562 (mem244 Elkies28.K28Z001.datum562 hm0) ⟨48979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum563 (mem244 Elkies28.K28Z001.datum563 hm1) ⟨48980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum564 (mem244 Elkies28.K28Z001.datum564 hm2) ⟨48981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141827

namespace Row141828
local instance : Fact (Nat.Prime 599281) := ⟨Elkies28.K28Z001.datum566.prime⟩
noncomputable def split : SplitData 599281 where
  t0 := Elkies28.K28Z001.datum566.translatedRoot
  t1 := Elkies28.K28Z001.datum567.translatedRoot
  t2 := Elkies28.K28Z001.datum568.translatedRoot
  exponent := Elkies28.K28Z001.datum566.exponent
  root0 := Elkies28.K28Z001.datum566.root
  root1 := Elkies28.K28Z001.datum567.root
  root2 := Elkies28.K28Z001.datum568.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141828)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48983, by decide⟩ ⟨48984, by decide⟩ ⟨48985, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141828) = [(48983, 2), (48984, 2), (48985, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum566 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum567 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum568 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum566 (mem244 Elkies28.K28Z001.datum566 hm0) ⟨48983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum567 (mem244 Elkies28.K28Z001.datum567 hm1) ⟨48984, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum568 (mem244 Elkies28.K28Z001.datum568 hm2) ⟨48985, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141828

namespace Row141829
local instance : Fact (Nat.Prime 599341) := ⟨Elkies28.K28Z001.datum571.prime⟩
noncomputable def split : SplitData 599341 where
  t0 := Elkies28.K28Z001.datum571.translatedRoot
  t1 := Elkies28.K28Z001.datum572.translatedRoot
  t2 := Elkies28.K28Z001.datum573.translatedRoot
  exponent := Elkies28.K28Z001.datum571.exponent
  root0 := Elkies28.K28Z001.datum571.root
  root1 := Elkies28.K28Z001.datum572.root
  root2 := Elkies28.K28Z001.datum573.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141829)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48988, by decide⟩ ⟨48989, by decide⟩ ⟨48990, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141829) = [(48988, 2), (48989, 2), (48990, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum571 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum572 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum573 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum571 (mem244 Elkies28.K28Z001.datum571 hm0) ⟨48988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum572 (mem244 Elkies28.K28Z001.datum572 hm1) ⟨48989, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum573 (mem244 Elkies28.K28Z001.datum573 hm2) ⟨48990, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141829

namespace Row141830
local instance : Fact (Nat.Prime 599371) := ⟨Elkies28.K28Z001.datum576.prime⟩
noncomputable def split : SplitData 599371 where
  t0 := Elkies28.K28Z001.datum576.translatedRoot
  t1 := Elkies28.K28Z001.datum577.translatedRoot
  t2 := Elkies28.K28Z001.datum578.translatedRoot
  exponent := Elkies28.K28Z001.datum576.exponent
  root0 := Elkies28.K28Z001.datum576.root
  root1 := Elkies28.K28Z001.datum577.root
  root2 := Elkies28.K28Z001.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141830)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨48993, by decide⟩ ⟨48994, by decide⟩ ⟨48995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141830) = [(48993, 2), (48994, 2), (48995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum576 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum577 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum578 ∈ Elkies28.K28C244.rawData := by simp [Elkies28.K28C244.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum576 (mem244 Elkies28.K28Z001.datum576 hm0) ⟨48993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum577 (mem244 Elkies28.K28Z001.datum577 hm1) ⟨48994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum578 (mem244 Elkies28.K28Z001.datum578 hm2) ⟨48995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141830

namespace Row141831
local instance : Fact (Nat.Prime 599591) := ⟨Elkies28.K28Z001.datum586.prime⟩
noncomputable def split : SplitData 599591 where
  t0 := Elkies28.K28Z001.datum586.translatedRoot
  t1 := Elkies28.K28Z001.datum587.translatedRoot
  t2 := Elkies28.K28Z001.datum588.translatedRoot
  exponent := Elkies28.K28Z001.datum586.exponent
  root0 := Elkies28.K28Z001.datum586.root
  root1 := Elkies28.K28Z001.datum587.root
  root2 := Elkies28.K28Z001.datum588.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141831)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49003, by decide⟩ ⟨49004, by decide⟩ ⟨49005, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141831) = [(49003, 2), (49004, 2), (49005, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum586 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum587 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum588 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum586 (mem245 Elkies28.K28Z001.datum586 hm0) ⟨49003, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum587 (mem245 Elkies28.K28Z001.datum587 hm1) ⟨49004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum588 (mem245 Elkies28.K28Z001.datum588 hm2) ⟨49005, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141831

namespace Row141832
local instance : Fact (Nat.Prime 599629) := ⟨Elkies28.K28Z001.datum593.prime⟩
noncomputable def split : SplitData 599629 where
  t0 := Elkies28.K28Z001.datum593.translatedRoot
  t1 := Elkies28.K28Z001.datum594.translatedRoot
  t2 := Elkies28.K28Z001.datum595.translatedRoot
  exponent := Elkies28.K28Z001.datum593.exponent
  root0 := Elkies28.K28Z001.datum593.root
  root1 := Elkies28.K28Z001.datum594.root
  root2 := Elkies28.K28Z001.datum595.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141832)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49010, by decide⟩ ⟨49011, by decide⟩ ⟨49012, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141832) = [(49010, 2), (49011, 2), (49012, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum593 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum594 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum595 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum593 (mem245 Elkies28.K28Z001.datum593 hm0) ⟨49010, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum594 (mem245 Elkies28.K28Z001.datum594 hm1) ⟨49011, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum595 (mem245 Elkies28.K28Z001.datum595 hm2) ⟨49012, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141832

namespace Row141833
local instance : Fact (Nat.Prime 599663) := ⟨Elkies28.K28Z001.datum596.prime⟩
noncomputable def split : SplitData 599663 where
  t0 := Elkies28.K28Z001.datum596.translatedRoot
  t1 := Elkies28.K28Z001.datum597.translatedRoot
  t2 := Elkies28.K28Z001.datum598.translatedRoot
  exponent := Elkies28.K28Z001.datum596.exponent
  root0 := Elkies28.K28Z001.datum596.root
  root1 := Elkies28.K28Z001.datum597.root
  root2 := Elkies28.K28Z001.datum598.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141833)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49013, by decide⟩ ⟨49014, by decide⟩ ⟨49015, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141833) = [(49013, 2), (49014, 2), (49015, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum596 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum597 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum598 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum596 (mem245 Elkies28.K28Z001.datum596 hm0) ⟨49013, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum597 (mem245 Elkies28.K28Z001.datum597 hm1) ⟨49014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum598 (mem245 Elkies28.K28Z001.datum598 hm2) ⟨49015, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141833

namespace Row141834
local instance : Fact (Nat.Prime 599719) := ⟨Elkies28.K28Z001.datum601.prime⟩
noncomputable def split : SplitData 599719 where
  t0 := Elkies28.K28Z001.datum601.translatedRoot
  t1 := Elkies28.K28Z001.datum602.translatedRoot
  t2 := Elkies28.K28Z001.datum603.translatedRoot
  exponent := Elkies28.K28Z001.datum601.exponent
  root0 := Elkies28.K28Z001.datum601.root
  root1 := Elkies28.K28Z001.datum602.root
  root2 := Elkies28.K28Z001.datum603.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141834)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49018, by decide⟩ ⟨49019, by decide⟩ ⟨49020, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141834) = [(49018, 2), (49019, 2), (49020, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum601 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum602 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum603 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum601 (mem245 Elkies28.K28Z001.datum601 hm0) ⟨49018, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum602 (mem245 Elkies28.K28Z001.datum602 hm1) ⟨49019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum603 (mem245 Elkies28.K28Z001.datum603 hm2) ⟨49020, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141834

namespace Row141835
local instance : Fact (Nat.Prime 599899) := ⟨Elkies28.K28Z001.datum610.prime⟩
noncomputable def split : SplitData 599899 where
  t0 := Elkies28.K28Z001.datum610.translatedRoot
  t1 := Elkies28.K28Z001.datum611.translatedRoot
  t2 := Elkies28.K28Z001.datum612.translatedRoot
  exponent := Elkies28.K28Z001.datum610.exponent
  root0 := Elkies28.K28Z001.datum610.root
  root1 := Elkies28.K28Z001.datum611.root
  root2 := Elkies28.K28Z001.datum612.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141835)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49027, by decide⟩ ⟨49028, by decide⟩ ⟨49029, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141835) = [(49027, 2), (49028, 2), (49029, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum610 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum611 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum612 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum610 (mem245 Elkies28.K28Z001.datum610 hm0) ⟨49027, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum611 (mem245 Elkies28.K28Z001.datum611 hm1) ⟨49028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum612 (mem245 Elkies28.K28Z001.datum612 hm2) ⟨49029, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141835

namespace Row141836
local instance : Fact (Nat.Prime 599959) := ⟨Elkies28.K28Z001.datum614.prime⟩
noncomputable def split : SplitData 599959 where
  t0 := Elkies28.K28Z001.datum614.translatedRoot
  t1 := Elkies28.K28Z001.datum615.translatedRoot
  t2 := Elkies28.K28Z001.datum616.translatedRoot
  exponent := Elkies28.K28Z001.datum614.exponent
  root0 := Elkies28.K28Z001.datum614.root
  root1 := Elkies28.K28Z001.datum615.root
  root2 := Elkies28.K28Z001.datum616.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141836)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49031, by decide⟩ ⟨49032, by decide⟩ ⟨49033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141836) = [(49031, 2), (49032, 2), (49033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum614 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum615 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum616 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum614 (mem245 Elkies28.K28Z001.datum614 hm0) ⟨49031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum615 (mem245 Elkies28.K28Z001.datum615 hm1) ⟨49032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum616 (mem245 Elkies28.K28Z001.datum616 hm2) ⟨49033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141836

namespace Row141837
local instance : Fact (Nat.Prime 600269) := ⟨Elkies28.K28Z001.datum633.prime⟩
noncomputable def split : SplitData 600269 where
  t0 := Elkies28.K28Z001.datum633.translatedRoot
  t1 := Elkies28.K28Z001.datum634.translatedRoot
  t2 := Elkies28.K28Z001.datum635.translatedRoot
  exponent := Elkies28.K28Z001.datum633.exponent
  root0 := Elkies28.K28Z001.datum633.root
  root1 := Elkies28.K28Z001.datum634.root
  root2 := Elkies28.K28Z001.datum635.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141837)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49050, by decide⟩ ⟨49051, by decide⟩ ⟨49052, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141837) = [(49050, 2), (49051, 2), (49052, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum633 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum634 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum635 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum633 (mem245 Elkies28.K28Z001.datum633 hm0) ⟨49050, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum634 (mem245 Elkies28.K28Z001.datum634 hm1) ⟨49051, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum635 (mem245 Elkies28.K28Z001.datum635 hm2) ⟨49052, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141837

namespace Row141838
local instance : Fact (Nat.Prime 600307) := ⟨Elkies28.K28Z001.datum638.prime⟩
noncomputable def split : SplitData 600307 where
  t0 := Elkies28.K28Z001.datum638.translatedRoot
  t1 := Elkies28.K28Z001.datum639.translatedRoot
  t2 := Elkies28.K28Z001.datum640.translatedRoot
  exponent := Elkies28.K28Z001.datum638.exponent
  root0 := Elkies28.K28Z001.datum638.root
  root1 := Elkies28.K28Z001.datum639.root
  root2 := Elkies28.K28Z001.datum640.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141838)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49055, by decide⟩ ⟨49056, by decide⟩ ⟨49057, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141838) = [(49055, 2), (49056, 2), (49057, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum638 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum639 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum640 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum638 (mem245 Elkies28.K28Z001.datum638 hm0) ⟨49055, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum639 (mem245 Elkies28.K28Z001.datum639 hm1) ⟨49056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum640 (mem245 Elkies28.K28Z001.datum640 hm2) ⟨49057, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141838

namespace Row141839
local instance : Fact (Nat.Prime 600317) := ⟨Elkies28.K28Z001.datum641.prime⟩
noncomputable def split : SplitData 600317 where
  t0 := Elkies28.K28Z001.datum641.translatedRoot
  t1 := Elkies28.K28Z001.datum642.translatedRoot
  t2 := Elkies28.K28Z001.datum643.translatedRoot
  exponent := Elkies28.K28Z001.datum641.exponent
  root0 := Elkies28.K28Z001.datum641.root
  root1 := Elkies28.K28Z001.datum642.root
  root2 := Elkies28.K28Z001.datum643.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141839)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49058, by decide⟩ ⟨49059, by decide⟩ ⟨49060, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141839) = [(49058, 2), (49059, 2), (49060, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum641 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum642 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum643 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum641 (mem245 Elkies28.K28Z001.datum641 hm0) ⟨49058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum642 (mem245 Elkies28.K28Z001.datum642 hm1) ⟨49059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum643 (mem245 Elkies28.K28Z001.datum643 hm2) ⟨49060, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141839

namespace Row141840
local instance : Fact (Nat.Prime 600407) := ⟨Elkies28.K28Z001.datum645.prime⟩
noncomputable def split : SplitData 600407 where
  t0 := Elkies28.K28Z001.datum645.translatedRoot
  t1 := Elkies28.K28Z001.datum646.translatedRoot
  t2 := Elkies28.K28Z001.datum647.translatedRoot
  exponent := Elkies28.K28Z001.datum645.exponent
  root0 := Elkies28.K28Z001.datum645.root
  root1 := Elkies28.K28Z001.datum646.root
  root2 := Elkies28.K28Z001.datum647.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141840)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49062, by decide⟩ ⟨49063, by decide⟩ ⟨49064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141840) = [(49062, 2), (49063, 2), (49064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum645 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum646 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum647 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum645 (mem245 Elkies28.K28Z001.datum645 hm0) ⟨49062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum646 (mem245 Elkies28.K28Z001.datum646 hm1) ⟨49063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum647 (mem245 Elkies28.K28Z001.datum647 hm2) ⟨49064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141840

namespace Row141841
local instance : Fact (Nat.Prime 600421) := ⟨Elkies28.K28Z001.datum648.prime⟩
noncomputable def split : SplitData 600421 where
  t0 := Elkies28.K28Z001.datum648.translatedRoot
  t1 := Elkies28.K28Z001.datum649.translatedRoot
  t2 := Elkies28.K28Z001.datum650.translatedRoot
  exponent := Elkies28.K28Z001.datum648.exponent
  root0 := Elkies28.K28Z001.datum648.root
  root1 := Elkies28.K28Z001.datum649.root
  root2 := Elkies28.K28Z001.datum650.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141841)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49065, by decide⟩ ⟨49066, by decide⟩ ⟨49067, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141841) = [(49065, 2), (49066, 2), (49067, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum648 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum649 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum650 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum648 (mem245 Elkies28.K28Z001.datum648 hm0) ⟨49065, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum649 (mem245 Elkies28.K28Z001.datum649 hm1) ⟨49066, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum650 (mem245 Elkies28.K28Z001.datum650 hm2) ⟨49067, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141841

namespace Row141842
local instance : Fact (Nat.Prime 600451) := ⟨Elkies28.K28Z001.datum653.prime⟩
noncomputable def split : SplitData 600451 where
  t0 := Elkies28.K28Z001.datum653.translatedRoot
  t1 := Elkies28.K28Z001.datum654.translatedRoot
  t2 := Elkies28.K28Z001.datum655.translatedRoot
  exponent := Elkies28.K28Z001.datum653.exponent
  root0 := Elkies28.K28Z001.datum653.root
  root1 := Elkies28.K28Z001.datum654.root
  root2 := Elkies28.K28Z001.datum655.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141842)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49070, by decide⟩ ⟨49071, by decide⟩ ⟨49072, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141842) = [(49070, 2), (49071, 2), (49072, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum653 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum654 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum655 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum653 (mem245 Elkies28.K28Z001.datum653 hm0) ⟨49070, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum654 (mem245 Elkies28.K28Z001.datum654 hm1) ⟨49071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum655 (mem245 Elkies28.K28Z001.datum655 hm2) ⟨49072, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141842

namespace Row141843
local instance : Fact (Nat.Prime 600577) := ⟨Elkies28.K28Z001.datum661.prime⟩
noncomputable def split : SplitData 600577 where
  t0 := Elkies28.K28Z001.datum661.translatedRoot
  t1 := Elkies28.K28Z001.datum662.translatedRoot
  t2 := Elkies28.K28Z001.datum663.translatedRoot
  exponent := Elkies28.K28Z001.datum661.exponent
  root0 := Elkies28.K28Z001.datum661.root
  root1 := Elkies28.K28Z001.datum662.root
  root2 := Elkies28.K28Z001.datum663.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141843)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49078, by decide⟩ ⟨49079, by decide⟩ ⟨49080, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141843) = [(49078, 2), (49079, 2), (49080, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum661 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum662 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum663 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum661 (mem245 Elkies28.K28Z001.datum661 hm0) ⟨49078, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum662 (mem245 Elkies28.K28Z001.datum662 hm1) ⟨49079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum663 (mem245 Elkies28.K28Z001.datum663 hm2) ⟨49080, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141843

namespace Row141844
local instance : Fact (Nat.Prime 600659) := ⟨Elkies28.K28Z001.datum666.prime⟩
noncomputable def split : SplitData 600659 where
  t0 := Elkies28.K28Z001.datum666.translatedRoot
  t1 := Elkies28.K28Z001.datum667.translatedRoot
  t2 := Elkies28.K28Z001.datum668.translatedRoot
  exponent := Elkies28.K28Z001.datum666.exponent
  root0 := Elkies28.K28Z001.datum666.root
  root1 := Elkies28.K28Z001.datum667.root
  root2 := Elkies28.K28Z001.datum668.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141844)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49083, by decide⟩ ⟨49084, by decide⟩ ⟨49085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141844) = [(49083, 2), (49084, 2), (49085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum666 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum667 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum668 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum666 (mem245 Elkies28.K28Z001.datum666 hm0) ⟨49083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum667 (mem245 Elkies28.K28Z001.datum667 hm1) ⟨49084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum668 (mem245 Elkies28.K28Z001.datum668 hm2) ⟨49085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141844

namespace Row141845
local instance : Fact (Nat.Prime 600877) := ⟨Elkies28.K28Z001.datum674.prime⟩
noncomputable def split : SplitData 600877 where
  t0 := Elkies28.K28Z001.datum674.translatedRoot
  t1 := Elkies28.K28Z001.datum675.translatedRoot
  t2 := Elkies28.K28Z001.datum676.translatedRoot
  exponent := Elkies28.K28Z001.datum674.exponent
  root0 := Elkies28.K28Z001.datum674.root
  root1 := Elkies28.K28Z001.datum675.root
  root2 := Elkies28.K28Z001.datum676.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141845)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49091, by decide⟩ ⟨49092, by decide⟩ ⟨49093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141845) = [(49091, 2), (49092, 2), (49093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum674 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum675 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum676 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum674 (mem245 Elkies28.K28Z001.datum674 hm0) ⟨49091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum675 (mem245 Elkies28.K28Z001.datum675 hm1) ⟨49092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum676 (mem245 Elkies28.K28Z001.datum676 hm2) ⟨49093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141845

namespace Row141846
local instance : Fact (Nat.Prime 600881) := ⟨Elkies28.K28Z001.datum677.prime⟩
noncomputable def split : SplitData 600881 where
  t0 := Elkies28.K28Z001.datum677.translatedRoot
  t1 := Elkies28.K28Z001.datum678.translatedRoot
  t2 := Elkies28.K28Z001.datum679.translatedRoot
  exponent := Elkies28.K28Z001.datum677.exponent
  root0 := Elkies28.K28Z001.datum677.root
  root1 := Elkies28.K28Z001.datum678.root
  root2 := Elkies28.K28Z001.datum679.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141846)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49094, by decide⟩ ⟨49095, by decide⟩ ⟨49096, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141846) = [(49094, 2), (49095, 2), (49096, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum677 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum678 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum679 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum677 (mem245 Elkies28.K28Z001.datum677 hm0) ⟨49094, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum678 (mem245 Elkies28.K28Z001.datum678 hm1) ⟨49095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum679 (mem245 Elkies28.K28Z001.datum679 hm2) ⟨49096, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141846

namespace Row141847
local instance : Fact (Nat.Prime 600959) := ⟨Elkies28.K28Z001.datum683.prime⟩
noncomputable def split : SplitData 600959 where
  t0 := Elkies28.K28Z001.datum683.translatedRoot
  t1 := Elkies28.K28Z001.datum684.translatedRoot
  t2 := Elkies28.K28Z001.datum685.translatedRoot
  exponent := Elkies28.K28Z001.datum683.exponent
  root0 := Elkies28.K28Z001.datum683.root
  root1 := Elkies28.K28Z001.datum684.root
  root2 := Elkies28.K28Z001.datum685.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 141847)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨49100, by decide⟩ ⟨49101, by decide⟩ ⟨49102, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 141847) = [(49100, 2), (49101, 2), (49102, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum683 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum684 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z001.datum685 ∈ Elkies28.K28C245.rawData := by simp [Elkies28.K28C245.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z001.datum683 (mem245 Elkies28.K28Z001.datum683 hm0) ⟨49100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum684 (mem245 Elkies28.K28Z001.datum684 hm1) ⟨49101, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z001.datum685 (mem245 Elkies28.K28Z001.datum685 hm2) ⟨49102, by decide⟩ (by rfl)]
    exact split.class_relation

end Row141847

def part000 : List (Fin 149155) := [rowFin 141748, rowFin 141749, rowFin 141750, rowFin 141751, rowFin 141752, rowFin 141753, rowFin 141754, rowFin 141755, rowFin 141756, rowFin 141757]

def part001 : List (Fin 149155) := [rowFin 141758, rowFin 141759, rowFin 141760, rowFin 141761, rowFin 141762, rowFin 141763, rowFin 141764, rowFin 141765, rowFin 141766, rowFin 141767]

def part002 : List (Fin 149155) := [rowFin 141768, rowFin 141769, rowFin 141770, rowFin 141771, rowFin 141772, rowFin 141773, rowFin 141774, rowFin 141775, rowFin 141776, rowFin 141777]

def part003 : List (Fin 149155) := [rowFin 141778, rowFin 141779, rowFin 141780, rowFin 141781, rowFin 141782, rowFin 141783, rowFin 141784, rowFin 141785, rowFin 141786, rowFin 141787]

def part004 : List (Fin 149155) := [rowFin 141788, rowFin 141789, rowFin 141790, rowFin 141791, rowFin 141792, rowFin 141793, rowFin 141794, rowFin 141795, rowFin 141796, rowFin 141797]

def part005 : List (Fin 149155) := [rowFin 141798, rowFin 141799, rowFin 141800, rowFin 141801, rowFin 141802, rowFin 141803, rowFin 141804, rowFin 141805, rowFin 141806, rowFin 141807]

def part006 : List (Fin 149155) := [rowFin 141808, rowFin 141809, rowFin 141810, rowFin 141811, rowFin 141812, rowFin 141813, rowFin 141814, rowFin 141815, rowFin 141816, rowFin 141817]

def part007 : List (Fin 149155) := [rowFin 141818, rowFin 141819, rowFin 141820, rowFin 141821, rowFin 141822, rowFin 141823, rowFin 141824, rowFin 141825, rowFin 141826, rowFin 141827]

def part008 : List (Fin 149155) := [rowFin 141828, rowFin 141829, rowFin 141830, rowFin 141831, rowFin 141832, rowFin 141833, rowFin 141834, rowFin 141835, rowFin 141836, rowFin 141837]

def part009 : List (Fin 149155) := [rowFin 141838, rowFin 141839, rowFin 141840, rowFin 141841, rowFin 141842, rowFin 141843, rowFin 141844, rowFin 141845, rowFin 141846, rowFin 141847]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141748.done (And.intro Row141749.done (And.intro Row141750.done (And.intro Row141751.done (And.intro Row141752.done (And.intro Row141753.done (And.intro Row141754.done (And.intro Row141755.done (And.intro Row141756.done (Row141757.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141758.done (And.intro Row141759.done (And.intro Row141760.done (And.intro Row141761.done (And.intro Row141762.done (And.intro Row141763.done (And.intro Row141764.done (And.intro Row141765.done (And.intro Row141766.done (Row141767.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141768.done (And.intro Row141769.done (And.intro Row141770.done (And.intro Row141771.done (And.intro Row141772.done (And.intro Row141773.done (And.intro Row141774.done (And.intro Row141775.done (And.intro Row141776.done (Row141777.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141778.done (And.intro Row141779.done (And.intro Row141780.done (And.intro Row141781.done (And.intro Row141782.done (And.intro Row141783.done (And.intro Row141784.done (And.intro Row141785.done (And.intro Row141786.done (Row141787.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141788.done (And.intro Row141789.done (And.intro Row141790.done (And.intro Row141791.done (And.intro Row141792.done (And.intro Row141793.done (And.intro Row141794.done (And.intro Row141795.done (And.intro Row141796.done (Row141797.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141798.done (And.intro Row141799.done (And.intro Row141800.done (And.intro Row141801.done (And.intro Row141802.done (And.intro Row141803.done (And.intro Row141804.done (And.intro Row141805.done (And.intro Row141806.done (Row141807.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141808.done (And.intro Row141809.done (And.intro Row141810.done (And.intro Row141811.done (And.intro Row141812.done (And.intro Row141813.done (And.intro Row141814.done (And.intro Row141815.done (And.intro Row141816.done (Row141817.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141818.done (And.intro Row141819.done (And.intro Row141820.done (And.intro Row141821.done (And.intro Row141822.done (And.intro Row141823.done (And.intro Row141824.done (And.intro Row141825.done (And.intro Row141826.done (Row141827.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141828.done (And.intro Row141829.done (And.intro Row141830.done (And.intro Row141831.done (And.intro Row141832.done (And.intro Row141833.done (And.intro Row141834.done (And.intro Row141835.done (And.intro Row141836.done (Row141837.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row141838.done (And.intro Row141839.done (And.intro Row141840.done (And.intro Row141841.done (And.intro Row141842.done (And.intro Row141843.done (And.intro Row141844.done (And.intro Row141845.done (And.intro Row141846.done (Row141847.done)))))))))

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
end Elkies28.ScalarShards.G082
