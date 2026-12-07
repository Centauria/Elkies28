import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z025
import roots.K28Z026

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G123
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem365 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C365.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))

private lemma mem366 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C366.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))

private lemma mem367 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C367.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N045.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))

private lemma mem368 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C368.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N005.rawData,
    Elkies28.K28T00N046.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))

namespace Row145848
local instance : Fact (Nat.Prime 925831) := ⟨Elkies28.K28Z025.datum662.prime⟩
noncomputable def split : SplitData 925831 where
  t0 := Elkies28.K28Z025.datum662.translatedRoot
  t1 := Elkies28.K28Z025.datum663.translatedRoot
  t2 := Elkies28.K28Z025.datum664.translatedRoot
  exponent := Elkies28.K28Z025.datum662.exponent
  root0 := Elkies28.K28Z025.datum662.root
  root1 := Elkies28.K28Z025.datum663.root
  root2 := Elkies28.K28Z025.datum664.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73079, by decide⟩ ⟨73080, by decide⟩ ⟨73081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145848) = [(73079, 2), (73080, 2), (73081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum662 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum663 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum664 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum662 (mem365 Elkies28.K28Z025.datum662 hm0) ⟨73079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum663 (mem365 Elkies28.K28Z025.datum663 hm1) ⟨73080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum664 (mem365 Elkies28.K28Z025.datum664 hm2) ⟨73081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145848

namespace Row145849
local instance : Fact (Nat.Prime 926099) := ⟨Elkies28.K28Z025.datum678.prime⟩
noncomputable def split : SplitData 926099 where
  t0 := Elkies28.K28Z025.datum678.translatedRoot
  t1 := Elkies28.K28Z025.datum679.translatedRoot
  t2 := Elkies28.K28Z025.datum680.translatedRoot
  exponent := Elkies28.K28Z025.datum678.exponent
  root0 := Elkies28.K28Z025.datum678.root
  root1 := Elkies28.K28Z025.datum679.root
  root2 := Elkies28.K28Z025.datum680.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73095, by decide⟩ ⟨73096, by decide⟩ ⟨73097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145849) = [(73095, 2), (73096, 2), (73097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum678 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum679 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum680 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum678 (mem365 Elkies28.K28Z025.datum678 hm0) ⟨73095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum679 (mem365 Elkies28.K28Z025.datum679 hm1) ⟨73096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum680 (mem365 Elkies28.K28Z025.datum680 hm2) ⟨73097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145849

namespace Row145850
local instance : Fact (Nat.Prime 926183) := ⟨Elkies28.K28Z025.datum685.prime⟩
noncomputable def split : SplitData 926183 where
  t0 := Elkies28.K28Z025.datum685.translatedRoot
  t1 := Elkies28.K28Z025.datum686.translatedRoot
  t2 := Elkies28.K28Z025.datum687.translatedRoot
  exponent := Elkies28.K28Z025.datum685.exponent
  root0 := Elkies28.K28Z025.datum685.root
  root1 := Elkies28.K28Z025.datum686.root
  root2 := Elkies28.K28Z025.datum687.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73102, by decide⟩ ⟨73103, by decide⟩ ⟨73104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145850) = [(73102, 2), (73103, 2), (73104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum685 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum686 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum687 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum685 (mem365 Elkies28.K28Z025.datum685 hm0) ⟨73102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum686 (mem365 Elkies28.K28Z025.datum686 hm1) ⟨73103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum687 (mem365 Elkies28.K28Z025.datum687 hm2) ⟨73104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145850

namespace Row145851
local instance : Fact (Nat.Prime 926239) := ⟨Elkies28.K28Z025.datum689.prime⟩
noncomputable def split : SplitData 926239 where
  t0 := Elkies28.K28Z025.datum689.translatedRoot
  t1 := Elkies28.K28Z025.datum690.translatedRoot
  t2 := Elkies28.K28Z025.datum691.translatedRoot
  exponent := Elkies28.K28Z025.datum689.exponent
  root0 := Elkies28.K28Z025.datum689.root
  root1 := Elkies28.K28Z025.datum690.root
  root2 := Elkies28.K28Z025.datum691.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73106, by decide⟩ ⟨73107, by decide⟩ ⟨73108, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145851) = [(73106, 2), (73107, 2), (73108, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum689 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum690 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum691 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum689 (mem365 Elkies28.K28Z025.datum689 hm0) ⟨73106, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum690 (mem365 Elkies28.K28Z025.datum690 hm1) ⟨73107, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum691 (mem365 Elkies28.K28Z025.datum691 hm2) ⟨73108, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145851

namespace Row145852
local instance : Fact (Nat.Prime 926353) := ⟨Elkies28.K28Z025.datum695.prime⟩
noncomputable def split : SplitData 926353 where
  t0 := Elkies28.K28Z025.datum695.translatedRoot
  t1 := Elkies28.K28Z025.datum696.translatedRoot
  t2 := Elkies28.K28Z025.datum697.translatedRoot
  exponent := Elkies28.K28Z025.datum695.exponent
  root0 := Elkies28.K28Z025.datum695.root
  root1 := Elkies28.K28Z025.datum696.root
  root2 := Elkies28.K28Z025.datum697.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73112, by decide⟩ ⟨73113, by decide⟩ ⟨73114, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145852) = [(73112, 2), (73113, 2), (73114, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum695 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum696 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum697 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum695 (mem365 Elkies28.K28Z025.datum695 hm0) ⟨73112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum696 (mem365 Elkies28.K28Z025.datum696 hm1) ⟨73113, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum697 (mem365 Elkies28.K28Z025.datum697 hm2) ⟨73114, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145852

namespace Row145853
local instance : Fact (Nat.Prime 926399) := ⟨Elkies28.K28Z025.datum699.prime⟩
noncomputable def split : SplitData 926399 where
  t0 := Elkies28.K28Z025.datum699.translatedRoot
  t1 := Elkies28.K28Z025.datum700.translatedRoot
  t2 := Elkies28.K28Z025.datum701.translatedRoot
  exponent := Elkies28.K28Z025.datum699.exponent
  root0 := Elkies28.K28Z025.datum699.root
  root1 := Elkies28.K28Z025.datum700.root
  root2 := Elkies28.K28Z025.datum701.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73116, by decide⟩ ⟨73117, by decide⟩ ⟨73118, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145853) = [(73116, 2), (73117, 2), (73118, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum699 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum700 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum701 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum699 (mem365 Elkies28.K28Z025.datum699 hm0) ⟨73116, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum700 (mem365 Elkies28.K28Z025.datum700 hm1) ⟨73117, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum701 (mem365 Elkies28.K28Z025.datum701 hm2) ⟨73118, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145853

namespace Row145854
local instance : Fact (Nat.Prime 926461) := ⟨Elkies28.K28Z025.datum705.prime⟩
noncomputable def split : SplitData 926461 where
  t0 := Elkies28.K28Z025.datum705.translatedRoot
  t1 := Elkies28.K28Z025.datum706.translatedRoot
  t2 := Elkies28.K28Z025.datum707.translatedRoot
  exponent := Elkies28.K28Z025.datum705.exponent
  root0 := Elkies28.K28Z025.datum705.root
  root1 := Elkies28.K28Z025.datum706.root
  root2 := Elkies28.K28Z025.datum707.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73122, by decide⟩ ⟨73123, by decide⟩ ⟨73124, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145854) = [(73122, 2), (73123, 2), (73124, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum705 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum706 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum707 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum705 (mem365 Elkies28.K28Z025.datum705 hm0) ⟨73122, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum706 (mem365 Elkies28.K28Z025.datum706 hm1) ⟨73123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum707 (mem365 Elkies28.K28Z025.datum707 hm2) ⟨73124, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145854

namespace Row145855
local instance : Fact (Nat.Prime 926537) := ⟨Elkies28.K28Z025.datum710.prime⟩
noncomputable def split : SplitData 926537 where
  t0 := Elkies28.K28Z025.datum710.translatedRoot
  t1 := Elkies28.K28Z025.datum711.translatedRoot
  t2 := Elkies28.K28Z025.datum712.translatedRoot
  exponent := Elkies28.K28Z025.datum710.exponent
  root0 := Elkies28.K28Z025.datum710.root
  root1 := Elkies28.K28Z025.datum711.root
  root2 := Elkies28.K28Z025.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73127, by decide⟩ ⟨73128, by decide⟩ ⟨73129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145855) = [(73127, 2), (73128, 2), (73129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum710 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum711 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum712 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum710 (mem365 Elkies28.K28Z025.datum710 hm0) ⟨73127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum711 (mem365 Elkies28.K28Z025.datum711 hm1) ⟨73128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum712 (mem365 Elkies28.K28Z025.datum712 hm2) ⟨73129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145855

namespace Row145856
local instance : Fact (Nat.Prime 926657) := ⟨Elkies28.K28Z025.datum717.prime⟩
noncomputable def split : SplitData 926657 where
  t0 := Elkies28.K28Z025.datum717.translatedRoot
  t1 := Elkies28.K28Z025.datum718.translatedRoot
  t2 := Elkies28.K28Z025.datum719.translatedRoot
  exponent := Elkies28.K28Z025.datum717.exponent
  root0 := Elkies28.K28Z025.datum717.root
  root1 := Elkies28.K28Z025.datum718.root
  root2 := Elkies28.K28Z025.datum719.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73134, by decide⟩ ⟨73135, by decide⟩ ⟨73136, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145856) = [(73134, 2), (73135, 2), (73136, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum717 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum718 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum719 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum717 (mem365 Elkies28.K28Z025.datum717 hm0) ⟨73134, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum718 (mem365 Elkies28.K28Z025.datum718 hm1) ⟨73135, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum719 (mem365 Elkies28.K28Z025.datum719 hm2) ⟨73136, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145856

namespace Row145857
local instance : Fact (Nat.Prime 926669) := ⟨Elkies28.K28Z025.datum721.prime⟩
noncomputable def split : SplitData 926669 where
  t0 := Elkies28.K28Z025.datum721.translatedRoot
  t1 := Elkies28.K28Z025.datum722.translatedRoot
  t2 := Elkies28.K28Z025.datum723.translatedRoot
  exponent := Elkies28.K28Z025.datum721.exponent
  root0 := Elkies28.K28Z025.datum721.root
  root1 := Elkies28.K28Z025.datum722.root
  root2 := Elkies28.K28Z025.datum723.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73138, by decide⟩ ⟨73139, by decide⟩ ⟨73140, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145857) = [(73138, 2), (73139, 2), (73140, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum721 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum722 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum723 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum721 (mem365 Elkies28.K28Z025.datum721 hm0) ⟨73138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum722 (mem365 Elkies28.K28Z025.datum722 hm1) ⟨73139, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum723 (mem365 Elkies28.K28Z025.datum723 hm2) ⟨73140, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145857

namespace Row145858
local instance : Fact (Nat.Prime 926741) := ⟨Elkies28.K28Z025.datum727.prime⟩
noncomputable def split : SplitData 926741 where
  t0 := Elkies28.K28Z025.datum727.translatedRoot
  t1 := Elkies28.K28Z025.datum728.translatedRoot
  t2 := Elkies28.K28Z025.datum729.translatedRoot
  exponent := Elkies28.K28Z025.datum727.exponent
  root0 := Elkies28.K28Z025.datum727.root
  root1 := Elkies28.K28Z025.datum728.root
  root2 := Elkies28.K28Z025.datum729.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73144, by decide⟩ ⟨73145, by decide⟩ ⟨73146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145858) = [(73144, 2), (73145, 2), (73146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum727 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum728 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum729 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum727 (mem365 Elkies28.K28Z025.datum727 hm0) ⟨73144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum728 (mem365 Elkies28.K28Z025.datum728 hm1) ⟨73145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum729 (mem365 Elkies28.K28Z025.datum729 hm2) ⟨73146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145858

namespace Row145859
local instance : Fact (Nat.Prime 927007) := ⟨Elkies28.K28Z025.datum743.prime⟩
noncomputable def split : SplitData 927007 where
  t0 := Elkies28.K28Z025.datum743.translatedRoot
  t1 := Elkies28.K28Z025.datum744.translatedRoot
  t2 := Elkies28.K28Z025.datum745.translatedRoot
  exponent := Elkies28.K28Z025.datum743.exponent
  root0 := Elkies28.K28Z025.datum743.root
  root1 := Elkies28.K28Z025.datum744.root
  root2 := Elkies28.K28Z025.datum745.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73160, by decide⟩ ⟨73161, by decide⟩ ⟨73162, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145859) = [(73160, 2), (73161, 2), (73162, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum743 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum744 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum745 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum743 (mem365 Elkies28.K28Z025.datum743 hm0) ⟨73160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum744 (mem365 Elkies28.K28Z025.datum744 hm1) ⟨73161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum745 (mem365 Elkies28.K28Z025.datum745 hm2) ⟨73162, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145859

namespace Row145860
local instance : Fact (Nat.Prime 927049) := ⟨Elkies28.K28Z025.datum746.prime⟩
noncomputable def split : SplitData 927049 where
  t0 := Elkies28.K28Z025.datum746.translatedRoot
  t1 := Elkies28.K28Z025.datum747.translatedRoot
  t2 := Elkies28.K28Z025.datum748.translatedRoot
  exponent := Elkies28.K28Z025.datum746.exponent
  root0 := Elkies28.K28Z025.datum746.root
  root1 := Elkies28.K28Z025.datum747.root
  root2 := Elkies28.K28Z025.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73163, by decide⟩ ⟨73164, by decide⟩ ⟨73165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145860) = [(73163, 2), (73164, 2), (73165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum746 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum747 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum748 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum746 (mem365 Elkies28.K28Z025.datum746 hm0) ⟨73163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum747 (mem365 Elkies28.K28Z025.datum747 hm1) ⟨73164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum748 (mem365 Elkies28.K28Z025.datum748 hm2) ⟨73165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145860

namespace Row145861
local instance : Fact (Nat.Prime 927077) := ⟨Elkies28.K28Z025.datum749.prime⟩
noncomputable def split : SplitData 927077 where
  t0 := Elkies28.K28Z025.datum749.translatedRoot
  t1 := Elkies28.K28Z025.datum750.translatedRoot
  t2 := Elkies28.K28Z025.datum751.translatedRoot
  exponent := Elkies28.K28Z025.datum749.exponent
  root0 := Elkies28.K28Z025.datum749.root
  root1 := Elkies28.K28Z025.datum750.root
  root2 := Elkies28.K28Z025.datum751.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73166, by decide⟩ ⟨73167, by decide⟩ ⟨73168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145861) = [(73166, 2), (73167, 2), (73168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum749 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum750 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum751 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum749 (mem365 Elkies28.K28Z025.datum749 hm0) ⟨73166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum750 (mem365 Elkies28.K28Z025.datum750 hm1) ⟨73167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum751 (mem365 Elkies28.K28Z025.datum751 hm2) ⟨73168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145861

namespace Row145862
local instance : Fact (Nat.Prime 927089) := ⟨Elkies28.K28Z025.datum753.prime⟩
noncomputable def split : SplitData 927089 where
  t0 := Elkies28.K28Z025.datum753.translatedRoot
  t1 := Elkies28.K28Z025.datum754.translatedRoot
  t2 := Elkies28.K28Z025.datum755.translatedRoot
  exponent := Elkies28.K28Z025.datum753.exponent
  root0 := Elkies28.K28Z025.datum753.root
  root1 := Elkies28.K28Z025.datum754.root
  root2 := Elkies28.K28Z025.datum755.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73170, by decide⟩ ⟨73171, by decide⟩ ⟨73172, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145862) = [(73170, 2), (73171, 2), (73172, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum753 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum754 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum755 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum753 (mem365 Elkies28.K28Z025.datum753 hm0) ⟨73170, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum754 (mem365 Elkies28.K28Z025.datum754 hm1) ⟨73171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum755 (mem365 Elkies28.K28Z025.datum755 hm2) ⟨73172, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145862

namespace Row145863
local instance : Fact (Nat.Prime 927097) := ⟨Elkies28.K28Z025.datum756.prime⟩
noncomputable def split : SplitData 927097 where
  t0 := Elkies28.K28Z025.datum756.translatedRoot
  t1 := Elkies28.K28Z025.datum757.translatedRoot
  t2 := Elkies28.K28Z025.datum758.translatedRoot
  exponent := Elkies28.K28Z025.datum756.exponent
  root0 := Elkies28.K28Z025.datum756.root
  root1 := Elkies28.K28Z025.datum757.root
  root2 := Elkies28.K28Z025.datum758.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73173, by decide⟩ ⟨73174, by decide⟩ ⟨73175, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145863) = [(73173, 2), (73174, 2), (73175, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum756 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum757 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum758 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum756 (mem365 Elkies28.K28Z025.datum756 hm0) ⟨73173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum757 (mem365 Elkies28.K28Z025.datum757 hm1) ⟨73174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum758 (mem365 Elkies28.K28Z025.datum758 hm2) ⟨73175, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145863

namespace Row145864
local instance : Fact (Nat.Prime 927191) := ⟨Elkies28.K28Z025.datum762.prime⟩
noncomputable def split : SplitData 927191 where
  t0 := Elkies28.K28Z025.datum762.translatedRoot
  t1 := Elkies28.K28Z025.datum763.translatedRoot
  t2 := Elkies28.K28Z025.datum764.translatedRoot
  exponent := Elkies28.K28Z025.datum762.exponent
  root0 := Elkies28.K28Z025.datum762.root
  root1 := Elkies28.K28Z025.datum763.root
  root2 := Elkies28.K28Z025.datum764.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73179, by decide⟩ ⟨73180, by decide⟩ ⟨73181, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145864) = [(73179, 2), (73180, 2), (73181, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum762 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum763 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum764 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum762 (mem365 Elkies28.K28Z025.datum762 hm0) ⟨73179, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum763 (mem365 Elkies28.K28Z025.datum763 hm1) ⟨73180, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum764 (mem365 Elkies28.K28Z025.datum764 hm2) ⟨73181, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145864

namespace Row145865
local instance : Fact (Nat.Prime 927313) := ⟨Elkies28.K28Z025.datum768.prime⟩
noncomputable def split : SplitData 927313 where
  t0 := Elkies28.K28Z025.datum768.translatedRoot
  t1 := Elkies28.K28Z025.datum769.translatedRoot
  t2 := Elkies28.K28Z025.datum770.translatedRoot
  exponent := Elkies28.K28Z025.datum768.exponent
  root0 := Elkies28.K28Z025.datum768.root
  root1 := Elkies28.K28Z025.datum769.root
  root2 := Elkies28.K28Z025.datum770.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73185, by decide⟩ ⟨73186, by decide⟩ ⟨73187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145865) = [(73185, 2), (73186, 2), (73187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum768 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum769 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum770 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum768 (mem365 Elkies28.K28Z025.datum768 hm0) ⟨73185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum769 (mem365 Elkies28.K28Z025.datum769 hm1) ⟨73186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum770 (mem365 Elkies28.K28Z025.datum770 hm2) ⟨73187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145865

namespace Row145866
local instance : Fact (Nat.Prime 927397) := ⟨Elkies28.K28Z025.datum773.prime⟩
noncomputable def split : SplitData 927397 where
  t0 := Elkies28.K28Z025.datum773.translatedRoot
  t1 := Elkies28.K28Z025.datum774.translatedRoot
  t2 := Elkies28.K28Z025.datum775.translatedRoot
  exponent := Elkies28.K28Z025.datum773.exponent
  root0 := Elkies28.K28Z025.datum773.root
  root1 := Elkies28.K28Z025.datum774.root
  root2 := Elkies28.K28Z025.datum775.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73190, by decide⟩ ⟨73191, by decide⟩ ⟨73192, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145866) = [(73190, 2), (73191, 2), (73192, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum773 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum774 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum775 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum773 (mem365 Elkies28.K28Z025.datum773 hm0) ⟨73190, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum774 (mem365 Elkies28.K28Z025.datum774 hm1) ⟨73191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum775 (mem365 Elkies28.K28Z025.datum775 hm2) ⟨73192, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145866

namespace Row145867
local instance : Fact (Nat.Prime 927497) := ⟨Elkies28.K28Z025.datum779.prime⟩
noncomputable def split : SplitData 927497 where
  t0 := Elkies28.K28Z025.datum779.translatedRoot
  t1 := Elkies28.K28Z025.datum780.translatedRoot
  t2 := Elkies28.K28Z025.datum781.translatedRoot
  exponent := Elkies28.K28Z025.datum779.exponent
  root0 := Elkies28.K28Z025.datum779.root
  root1 := Elkies28.K28Z025.datum780.root
  root2 := Elkies28.K28Z025.datum781.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73196, by decide⟩ ⟨73197, by decide⟩ ⟨73198, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145867) = [(73196, 2), (73197, 2), (73198, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum779 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum780 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum781 ∈ Elkies28.K28C365.rawData := by simp [Elkies28.K28C365.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum779 (mem365 Elkies28.K28Z025.datum779 hm0) ⟨73196, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum780 (mem365 Elkies28.K28Z025.datum780 hm1) ⟨73197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum781 (mem365 Elkies28.K28Z025.datum781 hm2) ⟨73198, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145867

namespace Row145868
local instance : Fact (Nat.Prime 927533) := ⟨Elkies28.K28Z025.datum783.prime⟩
noncomputable def split : SplitData 927533 where
  t0 := Elkies28.K28Z025.datum783.translatedRoot
  t1 := Elkies28.K28Z025.datum784.translatedRoot
  t2 := Elkies28.K28Z025.datum785.translatedRoot
  exponent := Elkies28.K28Z025.datum783.exponent
  root0 := Elkies28.K28Z025.datum783.root
  root1 := Elkies28.K28Z025.datum784.root
  root2 := Elkies28.K28Z025.datum785.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73200, by decide⟩ ⟨73201, by decide⟩ ⟨73202, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145868) = [(73200, 2), (73201, 2), (73202, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum783 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum784 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum785 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum783 (mem366 Elkies28.K28Z025.datum783 hm0) ⟨73200, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum784 (mem366 Elkies28.K28Z025.datum784 hm1) ⟨73201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum785 (mem366 Elkies28.K28Z025.datum785 hm2) ⟨73202, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145868

namespace Row145869
local instance : Fact (Nat.Prime 927643) := ⟨Elkies28.K28Z025.datum790.prime⟩
noncomputable def split : SplitData 927643 where
  t0 := Elkies28.K28Z025.datum790.translatedRoot
  t1 := Elkies28.K28Z025.datum791.translatedRoot
  t2 := Elkies28.K28Z025.datum792.translatedRoot
  exponent := Elkies28.K28Z025.datum790.exponent
  root0 := Elkies28.K28Z025.datum790.root
  root1 := Elkies28.K28Z025.datum791.root
  root2 := Elkies28.K28Z025.datum792.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73207, by decide⟩ ⟨73208, by decide⟩ ⟨73209, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145869) = [(73207, 2), (73208, 2), (73209, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum790 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum791 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum792 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum790 (mem366 Elkies28.K28Z025.datum790 hm0) ⟨73207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum791 (mem366 Elkies28.K28Z025.datum791 hm1) ⟨73208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum792 (mem366 Elkies28.K28Z025.datum792 hm2) ⟨73209, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145869

namespace Row145870
local instance : Fact (Nat.Prime 927727) := ⟨Elkies28.K28Z025.datum797.prime⟩
noncomputable def split : SplitData 927727 where
  t0 := Elkies28.K28Z025.datum797.translatedRoot
  t1 := Elkies28.K28Z025.datum798.translatedRoot
  t2 := Elkies28.K28Z025.datum799.translatedRoot
  exponent := Elkies28.K28Z025.datum797.exponent
  root0 := Elkies28.K28Z025.datum797.root
  root1 := Elkies28.K28Z025.datum798.root
  root2 := Elkies28.K28Z025.datum799.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73214, by decide⟩ ⟨73215, by decide⟩ ⟨73216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145870) = [(73214, 2), (73215, 2), (73216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum797 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum798 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum799 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum797 (mem366 Elkies28.K28Z025.datum797 hm0) ⟨73214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum798 (mem366 Elkies28.K28Z025.datum798 hm1) ⟨73215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum799 (mem366 Elkies28.K28Z025.datum799 hm2) ⟨73216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145870

namespace Row145871
local instance : Fact (Nat.Prime 927743) := ⟨Elkies28.K28Z025.datum800.prime⟩
noncomputable def split : SplitData 927743 where
  t0 := Elkies28.K28Z025.datum800.translatedRoot
  t1 := Elkies28.K28Z025.datum801.translatedRoot
  t2 := Elkies28.K28Z025.datum802.translatedRoot
  exponent := Elkies28.K28Z025.datum800.exponent
  root0 := Elkies28.K28Z025.datum800.root
  root1 := Elkies28.K28Z025.datum801.root
  root2 := Elkies28.K28Z025.datum802.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73217, by decide⟩ ⟨73218, by decide⟩ ⟨73219, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145871) = [(73217, 2), (73218, 2), (73219, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum800 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum801 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum802 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum800 (mem366 Elkies28.K28Z025.datum800 hm0) ⟨73217, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum801 (mem366 Elkies28.K28Z025.datum801 hm1) ⟨73218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum802 (mem366 Elkies28.K28Z025.datum802 hm2) ⟨73219, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145871

namespace Row145872
local instance : Fact (Nat.Prime 928099) := ⟨Elkies28.K28Z025.datum814.prime⟩
noncomputable def split : SplitData 928099 where
  t0 := Elkies28.K28Z025.datum814.translatedRoot
  t1 := Elkies28.K28Z025.datum815.translatedRoot
  t2 := Elkies28.K28Z025.datum816.translatedRoot
  exponent := Elkies28.K28Z025.datum814.exponent
  root0 := Elkies28.K28Z025.datum814.root
  root1 := Elkies28.K28Z025.datum815.root
  root2 := Elkies28.K28Z025.datum816.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73231, by decide⟩ ⟨73232, by decide⟩ ⟨73233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145872) = [(73231, 2), (73232, 2), (73233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum814 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum815 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum816 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum814 (mem366 Elkies28.K28Z025.datum814 hm0) ⟨73231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum815 (mem366 Elkies28.K28Z025.datum815 hm1) ⟨73232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum816 (mem366 Elkies28.K28Z025.datum816 hm2) ⟨73233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145872

namespace Row145873
local instance : Fact (Nat.Prime 928223) := ⟨Elkies28.K28Z025.datum820.prime⟩
noncomputable def split : SplitData 928223 where
  t0 := Elkies28.K28Z025.datum820.translatedRoot
  t1 := Elkies28.K28Z025.datum821.translatedRoot
  t2 := Elkies28.K28Z025.datum822.translatedRoot
  exponent := Elkies28.K28Z025.datum820.exponent
  root0 := Elkies28.K28Z025.datum820.root
  root1 := Elkies28.K28Z025.datum821.root
  root2 := Elkies28.K28Z025.datum822.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73237, by decide⟩ ⟨73238, by decide⟩ ⟨73239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145873) = [(73237, 2), (73238, 2), (73239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum820 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum821 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum822 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum820 (mem366 Elkies28.K28Z025.datum820 hm0) ⟨73237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum821 (mem366 Elkies28.K28Z025.datum821 hm1) ⟨73238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum822 (mem366 Elkies28.K28Z025.datum822 hm2) ⟨73239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145873

namespace Row145874
local instance : Fact (Nat.Prime 928273) := ⟨Elkies28.K28Z025.datum825.prime⟩
noncomputable def split : SplitData 928273 where
  t0 := Elkies28.K28Z025.datum825.translatedRoot
  t1 := Elkies28.K28Z025.datum826.translatedRoot
  t2 := Elkies28.K28Z025.datum827.translatedRoot
  exponent := Elkies28.K28Z025.datum825.exponent
  root0 := Elkies28.K28Z025.datum825.root
  root1 := Elkies28.K28Z025.datum826.root
  root2 := Elkies28.K28Z025.datum827.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73242, by decide⟩ ⟨73243, by decide⟩ ⟨73244, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145874) = [(73242, 2), (73243, 2), (73244, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum825 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum826 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum827 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum825 (mem366 Elkies28.K28Z025.datum825 hm0) ⟨73242, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum826 (mem366 Elkies28.K28Z025.datum826 hm1) ⟨73243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum827 (mem366 Elkies28.K28Z025.datum827 hm2) ⟨73244, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145874

namespace Row145875
local instance : Fact (Nat.Prime 928409) := ⟨Elkies28.K28Z025.datum833.prime⟩
noncomputable def split : SplitData 928409 where
  t0 := Elkies28.K28Z025.datum833.translatedRoot
  t1 := Elkies28.K28Z025.datum834.translatedRoot
  t2 := Elkies28.K28Z025.datum835.translatedRoot
  exponent := Elkies28.K28Z025.datum833.exponent
  root0 := Elkies28.K28Z025.datum833.root
  root1 := Elkies28.K28Z025.datum834.root
  root2 := Elkies28.K28Z025.datum835.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73250, by decide⟩ ⟨73251, by decide⟩ ⟨73252, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145875) = [(73250, 2), (73251, 2), (73252, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum833 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum834 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum835 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum833 (mem366 Elkies28.K28Z025.datum833 hm0) ⟨73250, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum834 (mem366 Elkies28.K28Z025.datum834 hm1) ⟨73251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum835 (mem366 Elkies28.K28Z025.datum835 hm2) ⟨73252, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145875

namespace Row145876
local instance : Fact (Nat.Prime 928469) := ⟨Elkies28.K28Z025.datum840.prime⟩
noncomputable def split : SplitData 928469 where
  t0 := Elkies28.K28Z025.datum840.translatedRoot
  t1 := Elkies28.K28Z025.datum841.translatedRoot
  t2 := Elkies28.K28Z025.datum842.translatedRoot
  exponent := Elkies28.K28Z025.datum840.exponent
  root0 := Elkies28.K28Z025.datum840.root
  root1 := Elkies28.K28Z025.datum841.root
  root2 := Elkies28.K28Z025.datum842.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73257, by decide⟩ ⟨73258, by decide⟩ ⟨73259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145876) = [(73257, 2), (73258, 2), (73259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum840 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum841 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum842 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum840 (mem366 Elkies28.K28Z025.datum840 hm0) ⟨73257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum841 (mem366 Elkies28.K28Z025.datum841 hm1) ⟨73258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum842 (mem366 Elkies28.K28Z025.datum842 hm2) ⟨73259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145876

namespace Row145877
local instance : Fact (Nat.Prime 928651) := ⟨Elkies28.K28Z025.datum852.prime⟩
noncomputable def split : SplitData 928651 where
  t0 := Elkies28.K28Z025.datum852.translatedRoot
  t1 := Elkies28.K28Z025.datum853.translatedRoot
  t2 := Elkies28.K28Z025.datum854.translatedRoot
  exponent := Elkies28.K28Z025.datum852.exponent
  root0 := Elkies28.K28Z025.datum852.root
  root1 := Elkies28.K28Z025.datum853.root
  root2 := Elkies28.K28Z025.datum854.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73269, by decide⟩ ⟨73270, by decide⟩ ⟨73271, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145877) = [(73269, 2), (73270, 2), (73271, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum852 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum853 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum854 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum852 (mem366 Elkies28.K28Z025.datum852 hm0) ⟨73269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum853 (mem366 Elkies28.K28Z025.datum853 hm1) ⟨73270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum854 (mem366 Elkies28.K28Z025.datum854 hm2) ⟨73271, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145877

namespace Row145878
local instance : Fact (Nat.Prime 928679) := ⟨Elkies28.K28Z025.datum855.prime⟩
noncomputable def split : SplitData 928679 where
  t0 := Elkies28.K28Z025.datum855.translatedRoot
  t1 := Elkies28.K28Z025.datum856.translatedRoot
  t2 := Elkies28.K28Z025.datum857.translatedRoot
  exponent := Elkies28.K28Z025.datum855.exponent
  root0 := Elkies28.K28Z025.datum855.root
  root1 := Elkies28.K28Z025.datum856.root
  root2 := Elkies28.K28Z025.datum857.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73272, by decide⟩ ⟨73273, by decide⟩ ⟨73274, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145878) = [(73272, 2), (73273, 2), (73274, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum855 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum856 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum857 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum855 (mem366 Elkies28.K28Z025.datum855 hm0) ⟨73272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum856 (mem366 Elkies28.K28Z025.datum856 hm1) ⟨73273, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum857 (mem366 Elkies28.K28Z025.datum857 hm2) ⟨73274, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145878

namespace Row145879
local instance : Fact (Nat.Prime 928699) := ⟨Elkies28.K28Z025.datum858.prime⟩
noncomputable def split : SplitData 928699 where
  t0 := Elkies28.K28Z025.datum858.translatedRoot
  t1 := Elkies28.K28Z025.datum859.translatedRoot
  t2 := Elkies28.K28Z025.datum860.translatedRoot
  exponent := Elkies28.K28Z025.datum858.exponent
  root0 := Elkies28.K28Z025.datum858.root
  root1 := Elkies28.K28Z025.datum859.root
  root2 := Elkies28.K28Z025.datum860.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73275, by decide⟩ ⟨73276, by decide⟩ ⟨73277, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145879) = [(73275, 2), (73276, 2), (73277, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum858 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum859 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum860 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum858 (mem366 Elkies28.K28Z025.datum858 hm0) ⟨73275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum859 (mem366 Elkies28.K28Z025.datum859 hm1) ⟨73276, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum860 (mem366 Elkies28.K28Z025.datum860 hm2) ⟨73277, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145879

namespace Row145880
local instance : Fact (Nat.Prime 928799) := ⟨Elkies28.K28Z025.datum865.prime⟩
noncomputable def split : SplitData 928799 where
  t0 := Elkies28.K28Z025.datum865.translatedRoot
  t1 := Elkies28.K28Z025.datum866.translatedRoot
  t2 := Elkies28.K28Z025.datum867.translatedRoot
  exponent := Elkies28.K28Z025.datum865.exponent
  root0 := Elkies28.K28Z025.datum865.root
  root1 := Elkies28.K28Z025.datum866.root
  root2 := Elkies28.K28Z025.datum867.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73282, by decide⟩ ⟨73283, by decide⟩ ⟨73284, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145880) = [(73282, 2), (73283, 2), (73284, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum865 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum866 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum867 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum865 (mem366 Elkies28.K28Z025.datum865 hm0) ⟨73282, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum866 (mem366 Elkies28.K28Z025.datum866 hm1) ⟨73283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum867 (mem366 Elkies28.K28Z025.datum867 hm2) ⟨73284, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145880

namespace Row145881
local instance : Fact (Nat.Prime 928849) := ⟨Elkies28.K28Z025.datum869.prime⟩
noncomputable def split : SplitData 928849 where
  t0 := Elkies28.K28Z025.datum869.translatedRoot
  t1 := Elkies28.K28Z025.datum870.translatedRoot
  t2 := Elkies28.K28Z025.datum871.translatedRoot
  exponent := Elkies28.K28Z025.datum869.exponent
  root0 := Elkies28.K28Z025.datum869.root
  root1 := Elkies28.K28Z025.datum870.root
  root2 := Elkies28.K28Z025.datum871.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73286, by decide⟩ ⟨73287, by decide⟩ ⟨73288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145881) = [(73286, 2), (73287, 2), (73288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum869 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum870 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum871 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum869 (mem366 Elkies28.K28Z025.datum869 hm0) ⟨73286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum870 (mem366 Elkies28.K28Z025.datum870 hm1) ⟨73287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum871 (mem366 Elkies28.K28Z025.datum871 hm2) ⟨73288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145881

namespace Row145882
local instance : Fact (Nat.Prime 929011) := ⟨Elkies28.K28Z025.datum877.prime⟩
noncomputable def split : SplitData 929011 where
  t0 := Elkies28.K28Z025.datum877.translatedRoot
  t1 := Elkies28.K28Z025.datum878.translatedRoot
  t2 := Elkies28.K28Z025.datum879.translatedRoot
  exponent := Elkies28.K28Z025.datum877.exponent
  root0 := Elkies28.K28Z025.datum877.root
  root1 := Elkies28.K28Z025.datum878.root
  root2 := Elkies28.K28Z025.datum879.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73294, by decide⟩ ⟨73295, by decide⟩ ⟨73296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145882) = [(73294, 2), (73295, 2), (73296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum877 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum878 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum879 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum877 (mem366 Elkies28.K28Z025.datum877 hm0) ⟨73294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum878 (mem366 Elkies28.K28Z025.datum878 hm1) ⟨73295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum879 (mem366 Elkies28.K28Z025.datum879 hm2) ⟨73296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145882

namespace Row145883
local instance : Fact (Nat.Prime 929141) := ⟨Elkies28.K28Z025.datum885.prime⟩
noncomputable def split : SplitData 929141 where
  t0 := Elkies28.K28Z025.datum885.translatedRoot
  t1 := Elkies28.K28Z025.datum886.translatedRoot
  t2 := Elkies28.K28Z025.datum887.translatedRoot
  exponent := Elkies28.K28Z025.datum885.exponent
  root0 := Elkies28.K28Z025.datum885.root
  root1 := Elkies28.K28Z025.datum886.root
  root2 := Elkies28.K28Z025.datum887.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73302, by decide⟩ ⟨73303, by decide⟩ ⟨73304, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145883) = [(73302, 2), (73303, 2), (73304, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum885 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum886 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum887 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum885 (mem366 Elkies28.K28Z025.datum885 hm0) ⟨73302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum886 (mem366 Elkies28.K28Z025.datum886 hm1) ⟨73303, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum887 (mem366 Elkies28.K28Z025.datum887 hm2) ⟨73304, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145883

namespace Row145884
local instance : Fact (Nat.Prime 929171) := ⟨Elkies28.K28Z025.datum890.prime⟩
noncomputable def split : SplitData 929171 where
  t0 := Elkies28.K28Z025.datum890.translatedRoot
  t1 := Elkies28.K28Z025.datum891.translatedRoot
  t2 := Elkies28.K28Z025.datum892.translatedRoot
  exponent := Elkies28.K28Z025.datum890.exponent
  root0 := Elkies28.K28Z025.datum890.root
  root1 := Elkies28.K28Z025.datum891.root
  root2 := Elkies28.K28Z025.datum892.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73307, by decide⟩ ⟨73308, by decide⟩ ⟨73309, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145884) = [(73307, 2), (73308, 2), (73309, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum890 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum891 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum892 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum890 (mem366 Elkies28.K28Z025.datum890 hm0) ⟨73307, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum891 (mem366 Elkies28.K28Z025.datum891 hm1) ⟨73308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum892 (mem366 Elkies28.K28Z025.datum892 hm2) ⟨73309, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145884

namespace Row145885
local instance : Fact (Nat.Prime 929239) := ⟨Elkies28.K28Z025.datum895.prime⟩
noncomputable def split : SplitData 929239 where
  t0 := Elkies28.K28Z025.datum895.translatedRoot
  t1 := Elkies28.K28Z025.datum896.translatedRoot
  t2 := Elkies28.K28Z025.datum897.translatedRoot
  exponent := Elkies28.K28Z025.datum895.exponent
  root0 := Elkies28.K28Z025.datum895.root
  root1 := Elkies28.K28Z025.datum896.root
  root2 := Elkies28.K28Z025.datum897.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73312, by decide⟩ ⟨73313, by decide⟩ ⟨73314, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145885) = [(73312, 2), (73313, 2), (73314, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum895 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum896 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum897 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum895 (mem366 Elkies28.K28Z025.datum895 hm0) ⟨73312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum896 (mem366 Elkies28.K28Z025.datum896 hm1) ⟨73313, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum897 (mem366 Elkies28.K28Z025.datum897 hm2) ⟨73314, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145885

namespace Row145886
local instance : Fact (Nat.Prime 929251) := ⟨Elkies28.K28Z025.datum898.prime⟩
noncomputable def split : SplitData 929251 where
  t0 := Elkies28.K28Z025.datum898.translatedRoot
  t1 := Elkies28.K28Z025.datum899.translatedRoot
  t2 := Elkies28.K28Z025.datum900.translatedRoot
  exponent := Elkies28.K28Z025.datum898.exponent
  root0 := Elkies28.K28Z025.datum898.root
  root1 := Elkies28.K28Z025.datum899.root
  root2 := Elkies28.K28Z025.datum900.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73315, by decide⟩ ⟨73316, by decide⟩ ⟨73317, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145886) = [(73315, 2), (73316, 2), (73317, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum898 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum899 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum900 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum898 (mem366 Elkies28.K28Z025.datum898 hm0) ⟨73315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum899 (mem366 Elkies28.K28Z025.datum899 hm1) ⟨73316, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum900 (mem366 Elkies28.K28Z025.datum900 hm2) ⟨73317, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145886

namespace Row145887
local instance : Fact (Nat.Prime 929497) := ⟨Elkies28.K28Z025.datum912.prime⟩
noncomputable def split : SplitData 929497 where
  t0 := Elkies28.K28Z025.datum912.translatedRoot
  t1 := Elkies28.K28Z025.datum913.translatedRoot
  t2 := Elkies28.K28Z025.datum914.translatedRoot
  exponent := Elkies28.K28Z025.datum912.exponent
  root0 := Elkies28.K28Z025.datum912.root
  root1 := Elkies28.K28Z025.datum913.root
  root2 := Elkies28.K28Z025.datum914.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73329, by decide⟩ ⟨73330, by decide⟩ ⟨73331, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145887) = [(73329, 2), (73330, 2), (73331, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum912 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum913 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum914 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum912 (mem366 Elkies28.K28Z025.datum912 hm0) ⟨73329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum913 (mem366 Elkies28.K28Z025.datum913 hm1) ⟨73330, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum914 (mem366 Elkies28.K28Z025.datum914 hm2) ⟨73331, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145887

namespace Row145888
local instance : Fact (Nat.Prime 929557) := ⟨Elkies28.K28Z025.datum917.prime⟩
noncomputable def split : SplitData 929557 where
  t0 := Elkies28.K28Z025.datum917.translatedRoot
  t1 := Elkies28.K28Z025.datum918.translatedRoot
  t2 := Elkies28.K28Z025.datum919.translatedRoot
  exponent := Elkies28.K28Z025.datum917.exponent
  root0 := Elkies28.K28Z025.datum917.root
  root1 := Elkies28.K28Z025.datum918.root
  root2 := Elkies28.K28Z025.datum919.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73334, by decide⟩ ⟨73335, by decide⟩ ⟨73336, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145888) = [(73334, 2), (73335, 2), (73336, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum917 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum918 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum919 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum917 (mem366 Elkies28.K28Z025.datum917 hm0) ⟨73334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum918 (mem366 Elkies28.K28Z025.datum918 hm1) ⟨73335, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum919 (mem366 Elkies28.K28Z025.datum919 hm2) ⟨73336, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145888

namespace Row145889
local instance : Fact (Nat.Prime 929623) := ⟨Elkies28.K28Z025.datum923.prime⟩
noncomputable def split : SplitData 929623 where
  t0 := Elkies28.K28Z025.datum923.translatedRoot
  t1 := Elkies28.K28Z025.datum924.translatedRoot
  t2 := Elkies28.K28Z025.datum925.translatedRoot
  exponent := Elkies28.K28Z025.datum923.exponent
  root0 := Elkies28.K28Z025.datum923.root
  root1 := Elkies28.K28Z025.datum924.root
  root2 := Elkies28.K28Z025.datum925.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73340, by decide⟩ ⟨73341, by decide⟩ ⟨73342, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145889) = [(73340, 2), (73341, 2), (73342, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum923 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum924 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum925 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum923 (mem366 Elkies28.K28Z025.datum923 hm0) ⟨73340, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum924 (mem366 Elkies28.K28Z025.datum924 hm1) ⟨73341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum925 (mem366 Elkies28.K28Z025.datum925 hm2) ⟨73342, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145889

namespace Row145890
local instance : Fact (Nat.Prime 929869) := ⟨Elkies28.K28Z025.datum937.prime⟩
noncomputable def split : SplitData 929869 where
  t0 := Elkies28.K28Z025.datum937.translatedRoot
  t1 := Elkies28.K28Z025.datum938.translatedRoot
  t2 := Elkies28.K28Z025.datum939.translatedRoot
  exponent := Elkies28.K28Z025.datum937.exponent
  root0 := Elkies28.K28Z025.datum937.root
  root1 := Elkies28.K28Z025.datum938.root
  root2 := Elkies28.K28Z025.datum939.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73354, by decide⟩ ⟨73355, by decide⟩ ⟨73356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145890) = [(73354, 2), (73355, 2), (73356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum937 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum938 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum939 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum937 (mem366 Elkies28.K28Z025.datum937 hm0) ⟨73354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum938 (mem366 Elkies28.K28Z025.datum938 hm1) ⟨73355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum939 (mem366 Elkies28.K28Z025.datum939 hm2) ⟨73356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145890

namespace Row145891
local instance : Fact (Nat.Prime 929881) := ⟨Elkies28.K28Z025.datum940.prime⟩
noncomputable def split : SplitData 929881 where
  t0 := Elkies28.K28Z025.datum940.translatedRoot
  t1 := Elkies28.K28Z025.datum941.translatedRoot
  t2 := Elkies28.K28Z025.datum942.translatedRoot
  exponent := Elkies28.K28Z025.datum940.exponent
  root0 := Elkies28.K28Z025.datum940.root
  root1 := Elkies28.K28Z025.datum941.root
  root2 := Elkies28.K28Z025.datum942.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73357, by decide⟩ ⟨73358, by decide⟩ ⟨73359, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145891) = [(73357, 2), (73358, 2), (73359, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum940 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum941 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum942 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum940 (mem366 Elkies28.K28Z025.datum940 hm0) ⟨73357, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum941 (mem366 Elkies28.K28Z025.datum941 hm1) ⟨73358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum942 (mem366 Elkies28.K28Z025.datum942 hm2) ⟨73359, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145891

namespace Row145892
local instance : Fact (Nat.Prime 929977) := ⟨Elkies28.K28Z025.datum946.prime⟩
noncomputable def split : SplitData 929977 where
  t0 := Elkies28.K28Z025.datum946.translatedRoot
  t1 := Elkies28.K28Z025.datum947.translatedRoot
  t2 := Elkies28.K28Z025.datum948.translatedRoot
  exponent := Elkies28.K28Z025.datum946.exponent
  root0 := Elkies28.K28Z025.datum946.root
  root1 := Elkies28.K28Z025.datum947.root
  root2 := Elkies28.K28Z025.datum948.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73363, by decide⟩ ⟨73364, by decide⟩ ⟨73365, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145892) = [(73363, 2), (73364, 2), (73365, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum946 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum947 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum948 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum946 (mem366 Elkies28.K28Z025.datum946 hm0) ⟨73363, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum947 (mem366 Elkies28.K28Z025.datum947 hm1) ⟨73364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum948 (mem366 Elkies28.K28Z025.datum948 hm2) ⟨73365, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145892

namespace Row145893
local instance : Fact (Nat.Prime 930071) := ⟨Elkies28.K28Z025.datum951.prime⟩
noncomputable def split : SplitData 930071 where
  t0 := Elkies28.K28Z025.datum951.translatedRoot
  t1 := Elkies28.K28Z025.datum952.translatedRoot
  t2 := Elkies28.K28Z025.datum953.translatedRoot
  exponent := Elkies28.K28Z025.datum951.exponent
  root0 := Elkies28.K28Z025.datum951.root
  root1 := Elkies28.K28Z025.datum952.root
  root2 := Elkies28.K28Z025.datum953.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73368, by decide⟩ ⟨73369, by decide⟩ ⟨73370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145893) = [(73368, 2), (73369, 2), (73370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum951 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum952 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum953 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum951 (mem366 Elkies28.K28Z025.datum951 hm0) ⟨73368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum952 (mem366 Elkies28.K28Z025.datum952 hm1) ⟨73369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum953 (mem366 Elkies28.K28Z025.datum953 hm2) ⟨73370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145893

namespace Row145894
local instance : Fact (Nat.Prime 930079) := ⟨Elkies28.K28Z025.datum956.prime⟩
noncomputable def split : SplitData 930079 where
  t0 := Elkies28.K28Z025.datum956.translatedRoot
  t1 := Elkies28.K28Z025.datum957.translatedRoot
  t2 := Elkies28.K28Z025.datum958.translatedRoot
  exponent := Elkies28.K28Z025.datum956.exponent
  root0 := Elkies28.K28Z025.datum956.root
  root1 := Elkies28.K28Z025.datum957.root
  root2 := Elkies28.K28Z025.datum958.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73373, by decide⟩ ⟨73374, by decide⟩ ⟨73375, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145894) = [(73373, 2), (73374, 2), (73375, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum956 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum957 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum958 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum956 (mem366 Elkies28.K28Z025.datum956 hm0) ⟨73373, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum957 (mem366 Elkies28.K28Z025.datum957 hm1) ⟨73374, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum958 (mem366 Elkies28.K28Z025.datum958 hm2) ⟨73375, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145894

namespace Row145895
local instance : Fact (Nat.Prime 930173) := ⟨Elkies28.K28Z025.datum962.prime⟩
noncomputable def split : SplitData 930173 where
  t0 := Elkies28.K28Z025.datum962.translatedRoot
  t1 := Elkies28.K28Z025.datum963.translatedRoot
  t2 := Elkies28.K28Z025.datum964.translatedRoot
  exponent := Elkies28.K28Z025.datum962.exponent
  root0 := Elkies28.K28Z025.datum962.root
  root1 := Elkies28.K28Z025.datum963.root
  root2 := Elkies28.K28Z025.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73379, by decide⟩ ⟨73380, by decide⟩ ⟨73381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145895) = [(73379, 2), (73380, 2), (73381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum962 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum963 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum964 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum962 (mem366 Elkies28.K28Z025.datum962 hm0) ⟨73379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum963 (mem366 Elkies28.K28Z025.datum963 hm1) ⟨73380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum964 (mem366 Elkies28.K28Z025.datum964 hm2) ⟨73381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145895

namespace Row145896
local instance : Fact (Nat.Prime 930287) := ⟨Elkies28.K28Z025.datum973.prime⟩
noncomputable def split : SplitData 930287 where
  t0 := Elkies28.K28Z025.datum973.translatedRoot
  t1 := Elkies28.K28Z025.datum974.translatedRoot
  t2 := Elkies28.K28Z025.datum975.translatedRoot
  exponent := Elkies28.K28Z025.datum973.exponent
  root0 := Elkies28.K28Z025.datum973.root
  root1 := Elkies28.K28Z025.datum974.root
  root2 := Elkies28.K28Z025.datum975.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73390, by decide⟩ ⟨73391, by decide⟩ ⟨73392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145896) = [(73390, 2), (73391, 2), (73392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum973 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum974 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum975 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum973 (mem366 Elkies28.K28Z025.datum973 hm0) ⟨73390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum974 (mem366 Elkies28.K28Z025.datum974 hm1) ⟨73391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum975 (mem366 Elkies28.K28Z025.datum975 hm2) ⟨73392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145896

namespace Row145897
local instance : Fact (Nat.Prime 930379) := ⟨Elkies28.K28Z025.datum977.prime⟩
noncomputable def split : SplitData 930379 where
  t0 := Elkies28.K28Z025.datum977.translatedRoot
  t1 := Elkies28.K28Z025.datum978.translatedRoot
  t2 := Elkies28.K28Z025.datum979.translatedRoot
  exponent := Elkies28.K28Z025.datum977.exponent
  root0 := Elkies28.K28Z025.datum977.root
  root1 := Elkies28.K28Z025.datum978.root
  root2 := Elkies28.K28Z025.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73394, by decide⟩ ⟨73395, by decide⟩ ⟨73396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145897) = [(73394, 2), (73395, 2), (73396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum977 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum978 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum979 ∈ Elkies28.K28C366.rawData := by simp [Elkies28.K28C366.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum977 (mem366 Elkies28.K28Z025.datum977 hm0) ⟨73394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum978 (mem366 Elkies28.K28Z025.datum978 hm1) ⟨73395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum979 (mem366 Elkies28.K28Z025.datum979 hm2) ⟨73396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145897

namespace Row145898
local instance : Fact (Nat.Prime 930637) := ⟨Elkies28.K28Z025.datum990.prime⟩
noncomputable def split : SplitData 930637 where
  t0 := Elkies28.K28Z025.datum990.translatedRoot
  t1 := Elkies28.K28Z025.datum991.translatedRoot
  t2 := Elkies28.K28Z025.datum992.translatedRoot
  exponent := Elkies28.K28Z025.datum990.exponent
  root0 := Elkies28.K28Z025.datum990.root
  root1 := Elkies28.K28Z025.datum991.root
  root2 := Elkies28.K28Z025.datum992.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73407, by decide⟩ ⟨73408, by decide⟩ ⟨73409, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145898) = [(73407, 2), (73408, 2), (73409, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum990 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum991 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum992 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum990 (mem367 Elkies28.K28Z025.datum990 hm0) ⟨73407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum991 (mem367 Elkies28.K28Z025.datum991 hm1) ⟨73408, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum992 (mem367 Elkies28.K28Z025.datum992 hm2) ⟨73409, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145898

namespace Row145899
local instance : Fact (Nat.Prime 930653) := ⟨Elkies28.K28Z025.datum993.prime⟩
noncomputable def split : SplitData 930653 where
  t0 := Elkies28.K28Z025.datum993.translatedRoot
  t1 := Elkies28.K28Z025.datum994.translatedRoot
  t2 := Elkies28.K28Z025.datum995.translatedRoot
  exponent := Elkies28.K28Z025.datum993.exponent
  root0 := Elkies28.K28Z025.datum993.root
  root1 := Elkies28.K28Z025.datum994.root
  root2 := Elkies28.K28Z025.datum995.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73410, by decide⟩ ⟨73411, by decide⟩ ⟨73412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145899) = [(73410, 2), (73411, 2), (73412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum993 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum994 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum995 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum993 (mem367 Elkies28.K28Z025.datum993 hm0) ⟨73410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum994 (mem367 Elkies28.K28Z025.datum994 hm1) ⟨73411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum995 (mem367 Elkies28.K28Z025.datum995 hm2) ⟨73412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145899

namespace Row145900
local instance : Fact (Nat.Prime 930667) := ⟨Elkies28.K28Z025.datum996.prime⟩
noncomputable def split : SplitData 930667 where
  t0 := Elkies28.K28Z025.datum996.translatedRoot
  t1 := Elkies28.K28Z025.datum997.translatedRoot
  t2 := Elkies28.K28Z025.datum998.translatedRoot
  exponent := Elkies28.K28Z025.datum996.exponent
  root0 := Elkies28.K28Z025.datum996.root
  root1 := Elkies28.K28Z025.datum997.root
  root2 := Elkies28.K28Z025.datum998.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73413, by decide⟩ ⟨73414, by decide⟩ ⟨73415, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145900) = [(73413, 2), (73414, 2), (73415, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum996 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum997 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z025.datum998 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z025.datum996 (mem367 Elkies28.K28Z025.datum996 hm0) ⟨73413, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum997 (mem367 Elkies28.K28Z025.datum997 hm1) ⟨73414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z025.datum998 (mem367 Elkies28.K28Z025.datum998 hm2) ⟨73415, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145900

namespace Row145901
local instance : Fact (Nat.Prime 930773) := ⟨Elkies28.K28Z026.datum003.prime⟩
noncomputable def split : SplitData 930773 where
  t0 := Elkies28.K28Z026.datum003.translatedRoot
  t1 := Elkies28.K28Z026.datum004.translatedRoot
  t2 := Elkies28.K28Z026.datum005.translatedRoot
  exponent := Elkies28.K28Z026.datum003.exponent
  root0 := Elkies28.K28Z026.datum003.root
  root1 := Elkies28.K28Z026.datum004.root
  root2 := Elkies28.K28Z026.datum005.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73420, by decide⟩ ⟨73421, by decide⟩ ⟨73422, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145901) = [(73420, 2), (73421, 2), (73422, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum003 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum004 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum005 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum003 (mem367 Elkies28.K28Z026.datum003 hm0) ⟨73420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum004 (mem367 Elkies28.K28Z026.datum004 hm1) ⟨73421, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum005 (mem367 Elkies28.K28Z026.datum005 hm2) ⟨73422, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145901

namespace Row145902
local instance : Fact (Nat.Prime 930817) := ⟨Elkies28.K28Z026.datum007.prime⟩
noncomputable def split : SplitData 930817 where
  t0 := Elkies28.K28Z026.datum007.translatedRoot
  t1 := Elkies28.K28Z026.datum008.translatedRoot
  t2 := Elkies28.K28Z026.datum009.translatedRoot
  exponent := Elkies28.K28Z026.datum007.exponent
  root0 := Elkies28.K28Z026.datum007.root
  root1 := Elkies28.K28Z026.datum008.root
  root2 := Elkies28.K28Z026.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73424, by decide⟩ ⟨73425, by decide⟩ ⟨73426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145902) = [(73424, 2), (73425, 2), (73426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum007 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum008 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum009 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum007 (mem367 Elkies28.K28Z026.datum007 hm0) ⟨73424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum008 (mem367 Elkies28.K28Z026.datum008 hm1) ⟨73425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum009 (mem367 Elkies28.K28Z026.datum009 hm2) ⟨73426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145902

namespace Row145903
local instance : Fact (Nat.Prime 930863) := ⟨Elkies28.K28Z026.datum012.prime⟩
noncomputable def split : SplitData 930863 where
  t0 := Elkies28.K28Z026.datum012.translatedRoot
  t1 := Elkies28.K28Z026.datum013.translatedRoot
  t2 := Elkies28.K28Z026.datum014.translatedRoot
  exponent := Elkies28.K28Z026.datum012.exponent
  root0 := Elkies28.K28Z026.datum012.root
  root1 := Elkies28.K28Z026.datum013.root
  root2 := Elkies28.K28Z026.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73429, by decide⟩ ⟨73430, by decide⟩ ⟨73431, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145903) = [(73429, 2), (73430, 2), (73431, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum012 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum013 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum014 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum012 (mem367 Elkies28.K28Z026.datum012 hm0) ⟨73429, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum013 (mem367 Elkies28.K28Z026.datum013 hm1) ⟨73430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum014 (mem367 Elkies28.K28Z026.datum014 hm2) ⟨73431, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145903

namespace Row145904
local instance : Fact (Nat.Prime 931153) := ⟨Elkies28.K28Z026.datum026.prime⟩
noncomputable def split : SplitData 931153 where
  t0 := Elkies28.K28Z026.datum026.translatedRoot
  t1 := Elkies28.K28Z026.datum027.translatedRoot
  t2 := Elkies28.K28Z026.datum028.translatedRoot
  exponent := Elkies28.K28Z026.datum026.exponent
  root0 := Elkies28.K28Z026.datum026.root
  root1 := Elkies28.K28Z026.datum027.root
  root2 := Elkies28.K28Z026.datum028.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73443, by decide⟩ ⟨73444, by decide⟩ ⟨73445, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145904) = [(73443, 2), (73444, 2), (73445, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum026 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum027 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum028 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum026 (mem367 Elkies28.K28Z026.datum026 hm0) ⟨73443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum027 (mem367 Elkies28.K28Z026.datum027 hm1) ⟨73444, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum028 (mem367 Elkies28.K28Z026.datum028 hm2) ⟨73445, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145904

namespace Row145905
local instance : Fact (Nat.Prime 931213) := ⟨Elkies28.K28Z026.datum032.prime⟩
noncomputable def split : SplitData 931213 where
  t0 := Elkies28.K28Z026.datum032.translatedRoot
  t1 := Elkies28.K28Z026.datum033.translatedRoot
  t2 := Elkies28.K28Z026.datum034.translatedRoot
  exponent := Elkies28.K28Z026.datum032.exponent
  root0 := Elkies28.K28Z026.datum032.root
  root1 := Elkies28.K28Z026.datum033.root
  root2 := Elkies28.K28Z026.datum034.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73449, by decide⟩ ⟨73450, by decide⟩ ⟨73451, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145905) = [(73449, 2), (73450, 2), (73451, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum032 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum033 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum034 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum032 (mem367 Elkies28.K28Z026.datum032 hm0) ⟨73449, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum033 (mem367 Elkies28.K28Z026.datum033 hm1) ⟨73450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum034 (mem367 Elkies28.K28Z026.datum034 hm2) ⟨73451, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145905

namespace Row145906
local instance : Fact (Nat.Prime 931313) := ⟨Elkies28.K28Z026.datum039.prime⟩
noncomputable def split : SplitData 931313 where
  t0 := Elkies28.K28Z026.datum039.translatedRoot
  t1 := Elkies28.K28Z026.datum040.translatedRoot
  t2 := Elkies28.K28Z026.datum041.translatedRoot
  exponent := Elkies28.K28Z026.datum039.exponent
  root0 := Elkies28.K28Z026.datum039.root
  root1 := Elkies28.K28Z026.datum040.root
  root2 := Elkies28.K28Z026.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73456, by decide⟩ ⟨73457, by decide⟩ ⟨73458, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145906) = [(73456, 2), (73457, 2), (73458, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum039 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum040 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum041 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum039 (mem367 Elkies28.K28Z026.datum039 hm0) ⟨73456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum040 (mem367 Elkies28.K28Z026.datum040 hm1) ⟨73457, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum041 (mem367 Elkies28.K28Z026.datum041 hm2) ⟨73458, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145906

namespace Row145907
local instance : Fact (Nat.Prime 931417) := ⟨Elkies28.K28Z026.datum045.prime⟩
noncomputable def split : SplitData 931417 where
  t0 := Elkies28.K28Z026.datum045.translatedRoot
  t1 := Elkies28.K28Z026.datum046.translatedRoot
  t2 := Elkies28.K28Z026.datum047.translatedRoot
  exponent := Elkies28.K28Z026.datum045.exponent
  root0 := Elkies28.K28Z026.datum045.root
  root1 := Elkies28.K28Z026.datum046.root
  root2 := Elkies28.K28Z026.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73462, by decide⟩ ⟨73463, by decide⟩ ⟨73464, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145907) = [(73462, 2), (73463, 2), (73464, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum045 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum046 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum047 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum045 (mem367 Elkies28.K28Z026.datum045 hm0) ⟨73462, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum046 (mem367 Elkies28.K28Z026.datum046 hm1) ⟨73463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum047 (mem367 Elkies28.K28Z026.datum047 hm2) ⟨73464, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145907

namespace Row145908
local instance : Fact (Nat.Prime 931639) := ⟨Elkies28.K28Z026.datum057.prime⟩
noncomputable def split : SplitData 931639 where
  t0 := Elkies28.K28Z026.datum057.translatedRoot
  t1 := Elkies28.K28Z026.datum058.translatedRoot
  t2 := Elkies28.K28Z026.datum059.translatedRoot
  exponent := Elkies28.K28Z026.datum057.exponent
  root0 := Elkies28.K28Z026.datum057.root
  root1 := Elkies28.K28Z026.datum058.root
  root2 := Elkies28.K28Z026.datum059.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73474, by decide⟩ ⟨73475, by decide⟩ ⟨73476, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145908) = [(73474, 2), (73475, 2), (73476, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum057 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum058 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum059 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum057 (mem367 Elkies28.K28Z026.datum057 hm0) ⟨73474, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum058 (mem367 Elkies28.K28Z026.datum058 hm1) ⟨73475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum059 (mem367 Elkies28.K28Z026.datum059 hm2) ⟨73476, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145908

namespace Row145909
local instance : Fact (Nat.Prime 931727) := ⟨Elkies28.K28Z026.datum061.prime⟩
noncomputable def split : SplitData 931727 where
  t0 := Elkies28.K28Z026.datum061.translatedRoot
  t1 := Elkies28.K28Z026.datum062.translatedRoot
  t2 := Elkies28.K28Z026.datum063.translatedRoot
  exponent := Elkies28.K28Z026.datum061.exponent
  root0 := Elkies28.K28Z026.datum061.root
  root1 := Elkies28.K28Z026.datum062.root
  root2 := Elkies28.K28Z026.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73478, by decide⟩ ⟨73479, by decide⟩ ⟨73480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145909) = [(73478, 2), (73479, 2), (73480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum061 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum062 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum063 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum061 (mem367 Elkies28.K28Z026.datum061 hm0) ⟨73478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum062 (mem367 Elkies28.K28Z026.datum062 hm1) ⟨73479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum063 (mem367 Elkies28.K28Z026.datum063 hm2) ⟨73480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145909

namespace Row145910
local instance : Fact (Nat.Prime 931739) := ⟨Elkies28.K28Z026.datum065.prime⟩
noncomputable def split : SplitData 931739 where
  t0 := Elkies28.K28Z026.datum065.translatedRoot
  t1 := Elkies28.K28Z026.datum066.translatedRoot
  t2 := Elkies28.K28Z026.datum067.translatedRoot
  exponent := Elkies28.K28Z026.datum065.exponent
  root0 := Elkies28.K28Z026.datum065.root
  root1 := Elkies28.K28Z026.datum066.root
  root2 := Elkies28.K28Z026.datum067.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73482, by decide⟩ ⟨73483, by decide⟩ ⟨73484, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145910) = [(73482, 2), (73483, 2), (73484, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum065 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum066 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum067 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum065 (mem367 Elkies28.K28Z026.datum065 hm0) ⟨73482, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum066 (mem367 Elkies28.K28Z026.datum066 hm1) ⟨73483, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum067 (mem367 Elkies28.K28Z026.datum067 hm2) ⟨73484, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145910

namespace Row145911
local instance : Fact (Nat.Prime 931757) := ⟨Elkies28.K28Z026.datum070.prime⟩
noncomputable def split : SplitData 931757 where
  t0 := Elkies28.K28Z026.datum070.translatedRoot
  t1 := Elkies28.K28Z026.datum071.translatedRoot
  t2 := Elkies28.K28Z026.datum072.translatedRoot
  exponent := Elkies28.K28Z026.datum070.exponent
  root0 := Elkies28.K28Z026.datum070.root
  root1 := Elkies28.K28Z026.datum071.root
  root2 := Elkies28.K28Z026.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73487, by decide⟩ ⟨73488, by decide⟩ ⟨73489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145911) = [(73487, 2), (73488, 2), (73489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum070 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum071 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum072 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum070 (mem367 Elkies28.K28Z026.datum070 hm0) ⟨73487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum071 (mem367 Elkies28.K28Z026.datum071 hm1) ⟨73488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum072 (mem367 Elkies28.K28Z026.datum072 hm2) ⟨73489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145911

namespace Row145912
local instance : Fact (Nat.Prime 931849) := ⟨Elkies28.K28Z026.datum075.prime⟩
noncomputable def split : SplitData 931849 where
  t0 := Elkies28.K28Z026.datum075.translatedRoot
  t1 := Elkies28.K28Z026.datum076.translatedRoot
  t2 := Elkies28.K28Z026.datum077.translatedRoot
  exponent := Elkies28.K28Z026.datum075.exponent
  root0 := Elkies28.K28Z026.datum075.root
  root1 := Elkies28.K28Z026.datum076.root
  root2 := Elkies28.K28Z026.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73492, by decide⟩ ⟨73493, by decide⟩ ⟨73494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145912) = [(73492, 2), (73493, 2), (73494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum075 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum076 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum077 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum075 (mem367 Elkies28.K28Z026.datum075 hm0) ⟨73492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum076 (mem367 Elkies28.K28Z026.datum076 hm1) ⟨73493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum077 (mem367 Elkies28.K28Z026.datum077 hm2) ⟨73494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145912

namespace Row145913
local instance : Fact (Nat.Prime 931859) := ⟨Elkies28.K28Z026.datum078.prime⟩
noncomputable def split : SplitData 931859 where
  t0 := Elkies28.K28Z026.datum078.translatedRoot
  t1 := Elkies28.K28Z026.datum079.translatedRoot
  t2 := Elkies28.K28Z026.datum080.translatedRoot
  exponent := Elkies28.K28Z026.datum078.exponent
  root0 := Elkies28.K28Z026.datum078.root
  root1 := Elkies28.K28Z026.datum079.root
  root2 := Elkies28.K28Z026.datum080.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73495, by decide⟩ ⟨73496, by decide⟩ ⟨73497, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145913) = [(73495, 2), (73496, 2), (73497, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum078 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum079 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum080 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum078 (mem367 Elkies28.K28Z026.datum078 hm0) ⟨73495, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum079 (mem367 Elkies28.K28Z026.datum079 hm1) ⟨73496, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum080 (mem367 Elkies28.K28Z026.datum080 hm2) ⟨73497, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145913

namespace Row145914
local instance : Fact (Nat.Prime 931873) := ⟨Elkies28.K28Z026.datum081.prime⟩
noncomputable def split : SplitData 931873 where
  t0 := Elkies28.K28Z026.datum081.translatedRoot
  t1 := Elkies28.K28Z026.datum082.translatedRoot
  t2 := Elkies28.K28Z026.datum083.translatedRoot
  exponent := Elkies28.K28Z026.datum081.exponent
  root0 := Elkies28.K28Z026.datum081.root
  root1 := Elkies28.K28Z026.datum082.root
  root2 := Elkies28.K28Z026.datum083.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73498, by decide⟩ ⟨73499, by decide⟩ ⟨73500, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145914) = [(73498, 2), (73499, 2), (73500, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum081 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum082 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum083 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum081 (mem367 Elkies28.K28Z026.datum081 hm0) ⟨73498, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum082 (mem367 Elkies28.K28Z026.datum082 hm1) ⟨73499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum083 (mem367 Elkies28.K28Z026.datum083 hm2) ⟨73500, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145914

namespace Row145915
local instance : Fact (Nat.Prime 931883) := ⟨Elkies28.K28Z026.datum085.prime⟩
noncomputable def split : SplitData 931883 where
  t0 := Elkies28.K28Z026.datum085.translatedRoot
  t1 := Elkies28.K28Z026.datum086.translatedRoot
  t2 := Elkies28.K28Z026.datum087.translatedRoot
  exponent := Elkies28.K28Z026.datum085.exponent
  root0 := Elkies28.K28Z026.datum085.root
  root1 := Elkies28.K28Z026.datum086.root
  root2 := Elkies28.K28Z026.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73502, by decide⟩ ⟨73503, by decide⟩ ⟨73504, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145915) = [(73502, 2), (73503, 2), (73504, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum085 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum086 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum087 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum085 (mem367 Elkies28.K28Z026.datum085 hm0) ⟨73502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum086 (mem367 Elkies28.K28Z026.datum086 hm1) ⟨73503, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum087 (mem367 Elkies28.K28Z026.datum087 hm2) ⟨73504, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145915

namespace Row145916
local instance : Fact (Nat.Prime 931949) := ⟨Elkies28.K28Z026.datum093.prime⟩
noncomputable def split : SplitData 931949 where
  t0 := Elkies28.K28Z026.datum093.translatedRoot
  t1 := Elkies28.K28Z026.datum094.translatedRoot
  t2 := Elkies28.K28Z026.datum095.translatedRoot
  exponent := Elkies28.K28Z026.datum093.exponent
  root0 := Elkies28.K28Z026.datum093.root
  root1 := Elkies28.K28Z026.datum094.root
  root2 := Elkies28.K28Z026.datum095.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73510, by decide⟩ ⟨73511, by decide⟩ ⟨73512, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145916) = [(73510, 2), (73511, 2), (73512, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum093 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum094 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum095 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum093 (mem367 Elkies28.K28Z026.datum093 hm0) ⟨73510, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum094 (mem367 Elkies28.K28Z026.datum094 hm1) ⟨73511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum095 (mem367 Elkies28.K28Z026.datum095 hm2) ⟨73512, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145916

namespace Row145917
local instance : Fact (Nat.Prime 932039) := ⟨Elkies28.K28Z026.datum100.prime⟩
noncomputable def split : SplitData 932039 where
  t0 := Elkies28.K28Z026.datum100.translatedRoot
  t1 := Elkies28.K28Z026.datum101.translatedRoot
  t2 := Elkies28.K28Z026.datum102.translatedRoot
  exponent := Elkies28.K28Z026.datum100.exponent
  root0 := Elkies28.K28Z026.datum100.root
  root1 := Elkies28.K28Z026.datum101.root
  root2 := Elkies28.K28Z026.datum102.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73517, by decide⟩ ⟨73518, by decide⟩ ⟨73519, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145917) = [(73517, 2), (73518, 2), (73519, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum100 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum101 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum102 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum100 (mem367 Elkies28.K28Z026.datum100 hm0) ⟨73517, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum101 (mem367 Elkies28.K28Z026.datum101 hm1) ⟨73518, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum102 (mem367 Elkies28.K28Z026.datum102 hm2) ⟨73519, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145917

namespace Row145918
local instance : Fact (Nat.Prime 932203) := ⟨Elkies28.K28Z026.datum110.prime⟩
noncomputable def split : SplitData 932203 where
  t0 := Elkies28.K28Z026.datum110.translatedRoot
  t1 := Elkies28.K28Z026.datum111.translatedRoot
  t2 := Elkies28.K28Z026.datum112.translatedRoot
  exponent := Elkies28.K28Z026.datum110.exponent
  root0 := Elkies28.K28Z026.datum110.root
  root1 := Elkies28.K28Z026.datum111.root
  root2 := Elkies28.K28Z026.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73527, by decide⟩ ⟨73528, by decide⟩ ⟨73529, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145918) = [(73527, 2), (73528, 2), (73529, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum110 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum111 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum112 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum110 (mem367 Elkies28.K28Z026.datum110 hm0) ⟨73527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum111 (mem367 Elkies28.K28Z026.datum111 hm1) ⟨73528, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum112 (mem367 Elkies28.K28Z026.datum112 hm2) ⟨73529, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145918

namespace Row145919
local instance : Fact (Nat.Prime 932209) := ⟨Elkies28.K28Z026.datum114.prime⟩
noncomputable def split : SplitData 932209 where
  t0 := Elkies28.K28Z026.datum114.translatedRoot
  t1 := Elkies28.K28Z026.datum115.translatedRoot
  t2 := Elkies28.K28Z026.datum116.translatedRoot
  exponent := Elkies28.K28Z026.datum114.exponent
  root0 := Elkies28.K28Z026.datum114.root
  root1 := Elkies28.K28Z026.datum115.root
  root2 := Elkies28.K28Z026.datum116.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73531, by decide⟩ ⟨73532, by decide⟩ ⟨73533, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145919) = [(73531, 2), (73532, 2), (73533, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum114 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum115 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum116 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum114 (mem367 Elkies28.K28Z026.datum114 hm0) ⟨73531, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum115 (mem367 Elkies28.K28Z026.datum115 hm1) ⟨73532, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum116 (mem367 Elkies28.K28Z026.datum116 hm2) ⟨73533, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145919

namespace Row145920
local instance : Fact (Nat.Prime 932317) := ⟨Elkies28.K28Z026.datum121.prime⟩
noncomputable def split : SplitData 932317 where
  t0 := Elkies28.K28Z026.datum121.translatedRoot
  t1 := Elkies28.K28Z026.datum122.translatedRoot
  t2 := Elkies28.K28Z026.datum123.translatedRoot
  exponent := Elkies28.K28Z026.datum121.exponent
  root0 := Elkies28.K28Z026.datum121.root
  root1 := Elkies28.K28Z026.datum122.root
  root2 := Elkies28.K28Z026.datum123.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73538, by decide⟩ ⟨73539, by decide⟩ ⟨73540, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145920) = [(73538, 2), (73539, 2), (73540, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum121 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum122 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum123 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum121 (mem367 Elkies28.K28Z026.datum121 hm0) ⟨73538, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum122 (mem367 Elkies28.K28Z026.datum122 hm1) ⟨73539, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum123 (mem367 Elkies28.K28Z026.datum123 hm2) ⟨73540, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145920

namespace Row145921
local instance : Fact (Nat.Prime 932353) := ⟨Elkies28.K28Z026.datum124.prime⟩
noncomputable def split : SplitData 932353 where
  t0 := Elkies28.K28Z026.datum124.translatedRoot
  t1 := Elkies28.K28Z026.datum125.translatedRoot
  t2 := Elkies28.K28Z026.datum126.translatedRoot
  exponent := Elkies28.K28Z026.datum124.exponent
  root0 := Elkies28.K28Z026.datum124.root
  root1 := Elkies28.K28Z026.datum125.root
  root2 := Elkies28.K28Z026.datum126.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73541, by decide⟩ ⟨73542, by decide⟩ ⟨73543, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145921) = [(73541, 2), (73542, 2), (73543, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum124 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum125 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum126 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum124 (mem367 Elkies28.K28Z026.datum124 hm0) ⟨73541, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum125 (mem367 Elkies28.K28Z026.datum125 hm1) ⟨73542, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum126 (mem367 Elkies28.K28Z026.datum126 hm2) ⟨73543, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145921

namespace Row145922
local instance : Fact (Nat.Prime 932471) := ⟨Elkies28.K28Z026.datum130.prime⟩
noncomputable def split : SplitData 932471 where
  t0 := Elkies28.K28Z026.datum130.translatedRoot
  t1 := Elkies28.K28Z026.datum131.translatedRoot
  t2 := Elkies28.K28Z026.datum132.translatedRoot
  exponent := Elkies28.K28Z026.datum130.exponent
  root0 := Elkies28.K28Z026.datum130.root
  root1 := Elkies28.K28Z026.datum131.root
  root2 := Elkies28.K28Z026.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73547, by decide⟩ ⟨73548, by decide⟩ ⟨73549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145922) = [(73547, 2), (73548, 2), (73549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum130 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum131 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum132 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum130 (mem367 Elkies28.K28Z026.datum130 hm0) ⟨73547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum131 (mem367 Elkies28.K28Z026.datum131 hm1) ⟨73548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum132 (mem367 Elkies28.K28Z026.datum132 hm2) ⟨73549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145922

namespace Row145923
local instance : Fact (Nat.Prime 932513) := ⟨Elkies28.K28Z026.datum134.prime⟩
noncomputable def split : SplitData 932513 where
  t0 := Elkies28.K28Z026.datum134.translatedRoot
  t1 := Elkies28.K28Z026.datum135.translatedRoot
  t2 := Elkies28.K28Z026.datum136.translatedRoot
  exponent := Elkies28.K28Z026.datum134.exponent
  root0 := Elkies28.K28Z026.datum134.root
  root1 := Elkies28.K28Z026.datum135.root
  root2 := Elkies28.K28Z026.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73551, by decide⟩ ⟨73552, by decide⟩ ⟨73553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145923) = [(73551, 2), (73552, 2), (73553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum134 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum135 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum136 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum134 (mem367 Elkies28.K28Z026.datum134 hm0) ⟨73551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum135 (mem367 Elkies28.K28Z026.datum135 hm1) ⟨73552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum136 (mem367 Elkies28.K28Z026.datum136 hm2) ⟨73553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145923

namespace Row145924
local instance : Fact (Nat.Prime 932521) := ⟨Elkies28.K28Z026.datum137.prime⟩
noncomputable def split : SplitData 932521 where
  t0 := Elkies28.K28Z026.datum137.translatedRoot
  t1 := Elkies28.K28Z026.datum138.translatedRoot
  t2 := Elkies28.K28Z026.datum139.translatedRoot
  exponent := Elkies28.K28Z026.datum137.exponent
  root0 := Elkies28.K28Z026.datum137.root
  root1 := Elkies28.K28Z026.datum138.root
  root2 := Elkies28.K28Z026.datum139.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73554, by decide⟩ ⟨73555, by decide⟩ ⟨73556, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145924) = [(73554, 2), (73555, 2), (73556, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum137 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum138 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum139 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum137 (mem367 Elkies28.K28Z026.datum137 hm0) ⟨73554, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum138 (mem367 Elkies28.K28Z026.datum138 hm1) ⟨73555, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum139 (mem367 Elkies28.K28Z026.datum139 hm2) ⟨73556, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145924

namespace Row145925
local instance : Fact (Nat.Prime 932609) := ⟨Elkies28.K28Z026.datum146.prime⟩
noncomputable def split : SplitData 932609 where
  t0 := Elkies28.K28Z026.datum146.translatedRoot
  t1 := Elkies28.K28Z026.datum147.translatedRoot
  t2 := Elkies28.K28Z026.datum148.translatedRoot
  exponent := Elkies28.K28Z026.datum146.exponent
  root0 := Elkies28.K28Z026.datum146.root
  root1 := Elkies28.K28Z026.datum147.root
  root2 := Elkies28.K28Z026.datum148.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73563, by decide⟩ ⟨73564, by decide⟩ ⟨73565, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145925) = [(73563, 2), (73564, 2), (73565, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum146 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum147 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum148 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum146 (mem367 Elkies28.K28Z026.datum146 hm0) ⟨73563, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum147 (mem367 Elkies28.K28Z026.datum147 hm1) ⟨73564, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum148 (mem367 Elkies28.K28Z026.datum148 hm2) ⟨73565, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145925

namespace Row145926
local instance : Fact (Nat.Prime 932779) := ⟨Elkies28.K28Z026.datum154.prime⟩
noncomputable def split : SplitData 932779 where
  t0 := Elkies28.K28Z026.datum154.translatedRoot
  t1 := Elkies28.K28Z026.datum155.translatedRoot
  t2 := Elkies28.K28Z026.datum156.translatedRoot
  exponent := Elkies28.K28Z026.datum154.exponent
  root0 := Elkies28.K28Z026.datum154.root
  root1 := Elkies28.K28Z026.datum155.root
  root2 := Elkies28.K28Z026.datum156.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73571, by decide⟩ ⟨73572, by decide⟩ ⟨73573, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145926) = [(73571, 2), (73572, 2), (73573, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum154 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum155 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum156 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum154 (mem367 Elkies28.K28Z026.datum154 hm0) ⟨73571, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum155 (mem367 Elkies28.K28Z026.datum155 hm1) ⟨73572, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum156 (mem367 Elkies28.K28Z026.datum156 hm2) ⟨73573, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145926

namespace Row145927
local instance : Fact (Nat.Prime 932819) := ⟨Elkies28.K28Z026.datum158.prime⟩
noncomputable def split : SplitData 932819 where
  t0 := Elkies28.K28Z026.datum158.translatedRoot
  t1 := Elkies28.K28Z026.datum159.translatedRoot
  t2 := Elkies28.K28Z026.datum160.translatedRoot
  exponent := Elkies28.K28Z026.datum158.exponent
  root0 := Elkies28.K28Z026.datum158.root
  root1 := Elkies28.K28Z026.datum159.root
  root2 := Elkies28.K28Z026.datum160.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73575, by decide⟩ ⟨73576, by decide⟩ ⟨73577, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145927) = [(73575, 2), (73576, 2), (73577, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum158 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum159 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum160 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum158 (mem367 Elkies28.K28Z026.datum158 hm0) ⟨73575, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum159 (mem367 Elkies28.K28Z026.datum159 hm1) ⟨73576, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum160 (mem367 Elkies28.K28Z026.datum160 hm2) ⟨73577, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145927

namespace Row145928
local instance : Fact (Nat.Prime 932923) := ⟨Elkies28.K28Z026.datum163.prime⟩
noncomputable def split : SplitData 932923 where
  t0 := Elkies28.K28Z026.datum163.translatedRoot
  t1 := Elkies28.K28Z026.datum164.translatedRoot
  t2 := Elkies28.K28Z026.datum165.translatedRoot
  exponent := Elkies28.K28Z026.datum163.exponent
  root0 := Elkies28.K28Z026.datum163.root
  root1 := Elkies28.K28Z026.datum164.root
  root2 := Elkies28.K28Z026.datum165.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73580, by decide⟩ ⟨73581, by decide⟩ ⟨73582, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145928) = [(73580, 2), (73581, 2), (73582, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum163 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum164 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum165 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum163 (mem367 Elkies28.K28Z026.datum163 hm0) ⟨73580, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum164 (mem367 Elkies28.K28Z026.datum164 hm1) ⟨73581, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum165 (mem367 Elkies28.K28Z026.datum165 hm2) ⟨73582, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145928

namespace Row145929
local instance : Fact (Nat.Prime 933059) := ⟨Elkies28.K28Z026.datum174.prime⟩
noncomputable def split : SplitData 933059 where
  t0 := Elkies28.K28Z026.datum174.translatedRoot
  t1 := Elkies28.K28Z026.datum175.translatedRoot
  t2 := Elkies28.K28Z026.datum176.translatedRoot
  exponent := Elkies28.K28Z026.datum174.exponent
  root0 := Elkies28.K28Z026.datum174.root
  root1 := Elkies28.K28Z026.datum175.root
  root2 := Elkies28.K28Z026.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73591, by decide⟩ ⟨73592, by decide⟩ ⟨73593, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145929) = [(73591, 2), (73592, 2), (73593, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum174 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum175 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum176 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum174 (mem367 Elkies28.K28Z026.datum174 hm0) ⟨73591, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum175 (mem367 Elkies28.K28Z026.datum175 hm1) ⟨73592, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum176 (mem367 Elkies28.K28Z026.datum176 hm2) ⟨73593, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145929

namespace Row145930
local instance : Fact (Nat.Prime 933157) := ⟨Elkies28.K28Z026.datum181.prime⟩
noncomputable def split : SplitData 933157 where
  t0 := Elkies28.K28Z026.datum181.translatedRoot
  t1 := Elkies28.K28Z026.datum182.translatedRoot
  t2 := Elkies28.K28Z026.datum183.translatedRoot
  exponent := Elkies28.K28Z026.datum181.exponent
  root0 := Elkies28.K28Z026.datum181.root
  root1 := Elkies28.K28Z026.datum182.root
  root2 := Elkies28.K28Z026.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73598, by decide⟩ ⟨73599, by decide⟩ ⟨73600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145930) = [(73598, 2), (73599, 2), (73600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum181 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum182 ∈ Elkies28.K28C367.rawData := by simp [Elkies28.K28C367.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum183 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum181 (mem367 Elkies28.K28Z026.datum181 hm0) ⟨73598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum182 (mem367 Elkies28.K28Z026.datum182 hm1) ⟨73599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum183 (mem368 Elkies28.K28Z026.datum183 hm2) ⟨73600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145930

namespace Row145931
local instance : Fact (Nat.Prime 933209) := ⟨Elkies28.K28Z026.datum186.prime⟩
noncomputable def split : SplitData 933209 where
  t0 := Elkies28.K28Z026.datum186.translatedRoot
  t1 := Elkies28.K28Z026.datum187.translatedRoot
  t2 := Elkies28.K28Z026.datum188.translatedRoot
  exponent := Elkies28.K28Z026.datum186.exponent
  root0 := Elkies28.K28Z026.datum186.root
  root1 := Elkies28.K28Z026.datum187.root
  root2 := Elkies28.K28Z026.datum188.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73603, by decide⟩ ⟨73604, by decide⟩ ⟨73605, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145931) = [(73603, 2), (73604, 2), (73605, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum186 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum187 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum188 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum186 (mem368 Elkies28.K28Z026.datum186 hm0) ⟨73603, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum187 (mem368 Elkies28.K28Z026.datum187 hm1) ⟨73604, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum188 (mem368 Elkies28.K28Z026.datum188 hm2) ⟨73605, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145931

namespace Row145932
local instance : Fact (Nat.Prime 933217) := ⟨Elkies28.K28Z026.datum189.prime⟩
noncomputable def split : SplitData 933217 where
  t0 := Elkies28.K28Z026.datum189.translatedRoot
  t1 := Elkies28.K28Z026.datum190.translatedRoot
  t2 := Elkies28.K28Z026.datum191.translatedRoot
  exponent := Elkies28.K28Z026.datum189.exponent
  root0 := Elkies28.K28Z026.datum189.root
  root1 := Elkies28.K28Z026.datum190.root
  root2 := Elkies28.K28Z026.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73606, by decide⟩ ⟨73607, by decide⟩ ⟨73608, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145932) = [(73606, 2), (73607, 2), (73608, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum189 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum190 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum191 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum189 (mem368 Elkies28.K28Z026.datum189 hm0) ⟨73606, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum190 (mem368 Elkies28.K28Z026.datum190 hm1) ⟨73607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum191 (mem368 Elkies28.K28Z026.datum191 hm2) ⟨73608, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145932

namespace Row145933
local instance : Fact (Nat.Prime 933221) := ⟨Elkies28.K28Z026.datum192.prime⟩
noncomputable def split : SplitData 933221 where
  t0 := Elkies28.K28Z026.datum192.translatedRoot
  t1 := Elkies28.K28Z026.datum193.translatedRoot
  t2 := Elkies28.K28Z026.datum194.translatedRoot
  exponent := Elkies28.K28Z026.datum192.exponent
  root0 := Elkies28.K28Z026.datum192.root
  root1 := Elkies28.K28Z026.datum193.root
  root2 := Elkies28.K28Z026.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73609, by decide⟩ ⟨73610, by decide⟩ ⟨73611, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145933) = [(73609, 2), (73610, 2), (73611, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum192 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum193 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum194 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum192 (mem368 Elkies28.K28Z026.datum192 hm0) ⟨73609, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum193 (mem368 Elkies28.K28Z026.datum193 hm1) ⟨73610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum194 (mem368 Elkies28.K28Z026.datum194 hm2) ⟨73611, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145933

namespace Row145934
local instance : Fact (Nat.Prime 933263) := ⟨Elkies28.K28Z026.datum196.prime⟩
noncomputable def split : SplitData 933263 where
  t0 := Elkies28.K28Z026.datum196.translatedRoot
  t1 := Elkies28.K28Z026.datum197.translatedRoot
  t2 := Elkies28.K28Z026.datum198.translatedRoot
  exponent := Elkies28.K28Z026.datum196.exponent
  root0 := Elkies28.K28Z026.datum196.root
  root1 := Elkies28.K28Z026.datum197.root
  root2 := Elkies28.K28Z026.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73613, by decide⟩ ⟨73614, by decide⟩ ⟨73615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145934) = [(73613, 2), (73614, 2), (73615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum196 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum197 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum198 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum196 (mem368 Elkies28.K28Z026.datum196 hm0) ⟨73613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum197 (mem368 Elkies28.K28Z026.datum197 hm1) ⟨73614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum198 (mem368 Elkies28.K28Z026.datum198 hm2) ⟨73615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145934

namespace Row145935
local instance : Fact (Nat.Prime 933313) := ⟨Elkies28.K28Z026.datum201.prime⟩
noncomputable def split : SplitData 933313 where
  t0 := Elkies28.K28Z026.datum201.translatedRoot
  t1 := Elkies28.K28Z026.datum202.translatedRoot
  t2 := Elkies28.K28Z026.datum203.translatedRoot
  exponent := Elkies28.K28Z026.datum201.exponent
  root0 := Elkies28.K28Z026.datum201.root
  root1 := Elkies28.K28Z026.datum202.root
  root2 := Elkies28.K28Z026.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73618, by decide⟩ ⟨73619, by decide⟩ ⟨73620, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145935) = [(73618, 2), (73619, 2), (73620, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum201 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum202 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum203 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum201 (mem368 Elkies28.K28Z026.datum201 hm0) ⟨73618, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum202 (mem368 Elkies28.K28Z026.datum202 hm1) ⟨73619, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum203 (mem368 Elkies28.K28Z026.datum203 hm2) ⟨73620, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145935

namespace Row145936
local instance : Fact (Nat.Prime 933389) := ⟨Elkies28.K28Z026.datum206.prime⟩
noncomputable def split : SplitData 933389 where
  t0 := Elkies28.K28Z026.datum206.translatedRoot
  t1 := Elkies28.K28Z026.datum207.translatedRoot
  t2 := Elkies28.K28Z026.datum208.translatedRoot
  exponent := Elkies28.K28Z026.datum206.exponent
  root0 := Elkies28.K28Z026.datum206.root
  root1 := Elkies28.K28Z026.datum207.root
  root2 := Elkies28.K28Z026.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73623, by decide⟩ ⟨73624, by decide⟩ ⟨73625, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145936) = [(73623, 2), (73624, 2), (73625, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum206 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum207 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum208 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum206 (mem368 Elkies28.K28Z026.datum206 hm0) ⟨73623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum207 (mem368 Elkies28.K28Z026.datum207 hm1) ⟨73624, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum208 (mem368 Elkies28.K28Z026.datum208 hm2) ⟨73625, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145936

namespace Row145937
local instance : Fact (Nat.Prime 933463) := ⟨Elkies28.K28Z026.datum212.prime⟩
noncomputable def split : SplitData 933463 where
  t0 := Elkies28.K28Z026.datum212.translatedRoot
  t1 := Elkies28.K28Z026.datum213.translatedRoot
  t2 := Elkies28.K28Z026.datum214.translatedRoot
  exponent := Elkies28.K28Z026.datum212.exponent
  root0 := Elkies28.K28Z026.datum212.root
  root1 := Elkies28.K28Z026.datum213.root
  root2 := Elkies28.K28Z026.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73629, by decide⟩ ⟨73630, by decide⟩ ⟨73631, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145937) = [(73629, 2), (73630, 2), (73631, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum212 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum213 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum214 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum212 (mem368 Elkies28.K28Z026.datum212 hm0) ⟨73629, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum213 (mem368 Elkies28.K28Z026.datum213 hm1) ⟨73630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum214 (mem368 Elkies28.K28Z026.datum214 hm2) ⟨73631, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145937

namespace Row145938
local instance : Fact (Nat.Prime 933601) := ⟨Elkies28.K28Z026.datum220.prime⟩
noncomputable def split : SplitData 933601 where
  t0 := Elkies28.K28Z026.datum220.translatedRoot
  t1 := Elkies28.K28Z026.datum221.translatedRoot
  t2 := Elkies28.K28Z026.datum222.translatedRoot
  exponent := Elkies28.K28Z026.datum220.exponent
  root0 := Elkies28.K28Z026.datum220.root
  root1 := Elkies28.K28Z026.datum221.root
  root2 := Elkies28.K28Z026.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73637, by decide⟩ ⟨73638, by decide⟩ ⟨73639, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145938) = [(73637, 2), (73638, 2), (73639, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum220 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum221 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum222 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum220 (mem368 Elkies28.K28Z026.datum220 hm0) ⟨73637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum221 (mem368 Elkies28.K28Z026.datum221 hm1) ⟨73638, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum222 (mem368 Elkies28.K28Z026.datum222 hm2) ⟨73639, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145938

namespace Row145939
local instance : Fact (Nat.Prime 933607) := ⟨Elkies28.K28Z026.datum223.prime⟩
noncomputable def split : SplitData 933607 where
  t0 := Elkies28.K28Z026.datum223.translatedRoot
  t1 := Elkies28.K28Z026.datum224.translatedRoot
  t2 := Elkies28.K28Z026.datum225.translatedRoot
  exponent := Elkies28.K28Z026.datum223.exponent
  root0 := Elkies28.K28Z026.datum223.root
  root1 := Elkies28.K28Z026.datum224.root
  root2 := Elkies28.K28Z026.datum225.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73640, by decide⟩ ⟨73641, by decide⟩ ⟨73642, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145939) = [(73640, 2), (73641, 2), (73642, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum223 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum224 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum225 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum223 (mem368 Elkies28.K28Z026.datum223 hm0) ⟨73640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum224 (mem368 Elkies28.K28Z026.datum224 hm1) ⟨73641, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum225 (mem368 Elkies28.K28Z026.datum225 hm2) ⟨73642, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145939

namespace Row145940
local instance : Fact (Nat.Prime 933677) := ⟨Elkies28.K28Z026.datum229.prime⟩
noncomputable def split : SplitData 933677 where
  t0 := Elkies28.K28Z026.datum229.translatedRoot
  t1 := Elkies28.K28Z026.datum230.translatedRoot
  t2 := Elkies28.K28Z026.datum231.translatedRoot
  exponent := Elkies28.K28Z026.datum229.exponent
  root0 := Elkies28.K28Z026.datum229.root
  root1 := Elkies28.K28Z026.datum230.root
  root2 := Elkies28.K28Z026.datum231.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73646, by decide⟩ ⟨73647, by decide⟩ ⟨73648, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145940) = [(73646, 2), (73647, 2), (73648, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum229 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum230 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum231 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum229 (mem368 Elkies28.K28Z026.datum229 hm0) ⟨73646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum230 (mem368 Elkies28.K28Z026.datum230 hm1) ⟨73647, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum231 (mem368 Elkies28.K28Z026.datum231 hm2) ⟨73648, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145940

namespace Row145941
local instance : Fact (Nat.Prime 933703) := ⟨Elkies28.K28Z026.datum232.prime⟩
noncomputable def split : SplitData 933703 where
  t0 := Elkies28.K28Z026.datum232.translatedRoot
  t1 := Elkies28.K28Z026.datum233.translatedRoot
  t2 := Elkies28.K28Z026.datum234.translatedRoot
  exponent := Elkies28.K28Z026.datum232.exponent
  root0 := Elkies28.K28Z026.datum232.root
  root1 := Elkies28.K28Z026.datum233.root
  root2 := Elkies28.K28Z026.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73649, by decide⟩ ⟨73650, by decide⟩ ⟨73651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145941) = [(73649, 2), (73650, 2), (73651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum232 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum233 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum234 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum232 (mem368 Elkies28.K28Z026.datum232 hm0) ⟨73649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum233 (mem368 Elkies28.K28Z026.datum233 hm1) ⟨73650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum234 (mem368 Elkies28.K28Z026.datum234 hm2) ⟨73651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145941

namespace Row145942
local instance : Fact (Nat.Prime 933787) := ⟨Elkies28.K28Z026.datum236.prime⟩
noncomputable def split : SplitData 933787 where
  t0 := Elkies28.K28Z026.datum236.translatedRoot
  t1 := Elkies28.K28Z026.datum237.translatedRoot
  t2 := Elkies28.K28Z026.datum238.translatedRoot
  exponent := Elkies28.K28Z026.datum236.exponent
  root0 := Elkies28.K28Z026.datum236.root
  root1 := Elkies28.K28Z026.datum237.root
  root2 := Elkies28.K28Z026.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73653, by decide⟩ ⟨73654, by decide⟩ ⟨73655, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145942) = [(73653, 2), (73654, 2), (73655, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum236 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum237 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum238 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum236 (mem368 Elkies28.K28Z026.datum236 hm0) ⟨73653, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum237 (mem368 Elkies28.K28Z026.datum237 hm1) ⟨73654, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum238 (mem368 Elkies28.K28Z026.datum238 hm2) ⟨73655, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145942

namespace Row145943
local instance : Fact (Nat.Prime 933923) := ⟨Elkies28.K28Z026.datum247.prime⟩
noncomputable def split : SplitData 933923 where
  t0 := Elkies28.K28Z026.datum247.translatedRoot
  t1 := Elkies28.K28Z026.datum248.translatedRoot
  t2 := Elkies28.K28Z026.datum249.translatedRoot
  exponent := Elkies28.K28Z026.datum247.exponent
  root0 := Elkies28.K28Z026.datum247.root
  root1 := Elkies28.K28Z026.datum248.root
  root2 := Elkies28.K28Z026.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73664, by decide⟩ ⟨73665, by decide⟩ ⟨73666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145943) = [(73664, 2), (73665, 2), (73666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum247 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum248 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum249 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum247 (mem368 Elkies28.K28Z026.datum247 hm0) ⟨73664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum248 (mem368 Elkies28.K28Z026.datum248 hm1) ⟨73665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum249 (mem368 Elkies28.K28Z026.datum249 hm2) ⟨73666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145943

namespace Row145944
local instance : Fact (Nat.Prime 933931) := ⟨Elkies28.K28Z026.datum250.prime⟩
noncomputable def split : SplitData 933931 where
  t0 := Elkies28.K28Z026.datum250.translatedRoot
  t1 := Elkies28.K28Z026.datum251.translatedRoot
  t2 := Elkies28.K28Z026.datum252.translatedRoot
  exponent := Elkies28.K28Z026.datum250.exponent
  root0 := Elkies28.K28Z026.datum250.root
  root1 := Elkies28.K28Z026.datum251.root
  root2 := Elkies28.K28Z026.datum252.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73667, by decide⟩ ⟨73668, by decide⟩ ⟨73669, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145944) = [(73667, 2), (73668, 2), (73669, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum250 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum251 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum252 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum250 (mem368 Elkies28.K28Z026.datum250 hm0) ⟨73667, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum251 (mem368 Elkies28.K28Z026.datum251 hm1) ⟨73668, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum252 (mem368 Elkies28.K28Z026.datum252 hm2) ⟨73669, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145944

namespace Row145945
local instance : Fact (Nat.Prime 934127) := ⟨Elkies28.K28Z026.datum267.prime⟩
noncomputable def split : SplitData 934127 where
  t0 := Elkies28.K28Z026.datum267.translatedRoot
  t1 := Elkies28.K28Z026.datum268.translatedRoot
  t2 := Elkies28.K28Z026.datum269.translatedRoot
  exponent := Elkies28.K28Z026.datum267.exponent
  root0 := Elkies28.K28Z026.datum267.root
  root1 := Elkies28.K28Z026.datum268.root
  root2 := Elkies28.K28Z026.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73684, by decide⟩ ⟨73685, by decide⟩ ⟨73686, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145945) = [(73684, 2), (73685, 2), (73686, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum267 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum268 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum269 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum267 (mem368 Elkies28.K28Z026.datum267 hm0) ⟨73684, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum268 (mem368 Elkies28.K28Z026.datum268 hm1) ⟨73685, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum269 (mem368 Elkies28.K28Z026.datum269 hm2) ⟨73686, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145945

namespace Row145946
local instance : Fact (Nat.Prime 934187) := ⟨Elkies28.K28Z026.datum270.prime⟩
noncomputable def split : SplitData 934187 where
  t0 := Elkies28.K28Z026.datum270.translatedRoot
  t1 := Elkies28.K28Z026.datum271.translatedRoot
  t2 := Elkies28.K28Z026.datum272.translatedRoot
  exponent := Elkies28.K28Z026.datum270.exponent
  root0 := Elkies28.K28Z026.datum270.root
  root1 := Elkies28.K28Z026.datum271.root
  root2 := Elkies28.K28Z026.datum272.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73687, by decide⟩ ⟨73688, by decide⟩ ⟨73689, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145946) = [(73687, 2), (73688, 2), (73689, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum270 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum271 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum272 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum270 (mem368 Elkies28.K28Z026.datum270 hm0) ⟨73687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum271 (mem368 Elkies28.K28Z026.datum271 hm1) ⟨73688, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum272 (mem368 Elkies28.K28Z026.datum272 hm2) ⟨73689, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145946

namespace Row145947
local instance : Fact (Nat.Prime 934403) := ⟨Elkies28.K28Z026.datum280.prime⟩
noncomputable def split : SplitData 934403 where
  t0 := Elkies28.K28Z026.datum280.translatedRoot
  t1 := Elkies28.K28Z026.datum281.translatedRoot
  t2 := Elkies28.K28Z026.datum282.translatedRoot
  exponent := Elkies28.K28Z026.datum280.exponent
  root0 := Elkies28.K28Z026.datum280.root
  root1 := Elkies28.K28Z026.datum281.root
  root2 := Elkies28.K28Z026.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 145947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨73697, by decide⟩ ⟨73698, by decide⟩ ⟨73699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 145947) = [(73697, 2), (73698, 2), (73699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum280 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum281 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z026.datum282 ∈ Elkies28.K28C368.rawData := by simp [Elkies28.K28C368.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z026.datum280 (mem368 Elkies28.K28Z026.datum280 hm0) ⟨73697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum281 (mem368 Elkies28.K28Z026.datum281 hm1) ⟨73698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z026.datum282 (mem368 Elkies28.K28Z026.datum282 hm2) ⟨73699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row145947

def part000 : List (Fin 149155) := [rowFin 145848, rowFin 145849, rowFin 145850, rowFin 145851, rowFin 145852, rowFin 145853, rowFin 145854, rowFin 145855, rowFin 145856, rowFin 145857]

def part001 : List (Fin 149155) := [rowFin 145858, rowFin 145859, rowFin 145860, rowFin 145861, rowFin 145862, rowFin 145863, rowFin 145864, rowFin 145865, rowFin 145866, rowFin 145867]

def part002 : List (Fin 149155) := [rowFin 145868, rowFin 145869, rowFin 145870, rowFin 145871, rowFin 145872, rowFin 145873, rowFin 145874, rowFin 145875, rowFin 145876, rowFin 145877]

def part003 : List (Fin 149155) := [rowFin 145878, rowFin 145879, rowFin 145880, rowFin 145881, rowFin 145882, rowFin 145883, rowFin 145884, rowFin 145885, rowFin 145886, rowFin 145887]

def part004 : List (Fin 149155) := [rowFin 145888, rowFin 145889, rowFin 145890, rowFin 145891, rowFin 145892, rowFin 145893, rowFin 145894, rowFin 145895, rowFin 145896, rowFin 145897]

def part005 : List (Fin 149155) := [rowFin 145898, rowFin 145899, rowFin 145900, rowFin 145901, rowFin 145902, rowFin 145903, rowFin 145904, rowFin 145905, rowFin 145906, rowFin 145907]

def part006 : List (Fin 149155) := [rowFin 145908, rowFin 145909, rowFin 145910, rowFin 145911, rowFin 145912, rowFin 145913, rowFin 145914, rowFin 145915, rowFin 145916, rowFin 145917]

def part007 : List (Fin 149155) := [rowFin 145918, rowFin 145919, rowFin 145920, rowFin 145921, rowFin 145922, rowFin 145923, rowFin 145924, rowFin 145925, rowFin 145926, rowFin 145927]

def part008 : List (Fin 149155) := [rowFin 145928, rowFin 145929, rowFin 145930, rowFin 145931, rowFin 145932, rowFin 145933, rowFin 145934, rowFin 145935, rowFin 145936, rowFin 145937]

def part009 : List (Fin 149155) := [rowFin 145938, rowFin 145939, rowFin 145940, rowFin 145941, rowFin 145942, rowFin 145943, rowFin 145944, rowFin 145945, rowFin 145946, rowFin 145947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145848.done (And.intro Row145849.done (And.intro Row145850.done (And.intro Row145851.done (And.intro Row145852.done (And.intro Row145853.done (And.intro Row145854.done (And.intro Row145855.done (And.intro Row145856.done (Row145857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145858.done (And.intro Row145859.done (And.intro Row145860.done (And.intro Row145861.done (And.intro Row145862.done (And.intro Row145863.done (And.intro Row145864.done (And.intro Row145865.done (And.intro Row145866.done (Row145867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145868.done (And.intro Row145869.done (And.intro Row145870.done (And.intro Row145871.done (And.intro Row145872.done (And.intro Row145873.done (And.intro Row145874.done (And.intro Row145875.done (And.intro Row145876.done (Row145877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145878.done (And.intro Row145879.done (And.intro Row145880.done (And.intro Row145881.done (And.intro Row145882.done (And.intro Row145883.done (And.intro Row145884.done (And.intro Row145885.done (And.intro Row145886.done (Row145887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145888.done (And.intro Row145889.done (And.intro Row145890.done (And.intro Row145891.done (And.intro Row145892.done (And.intro Row145893.done (And.intro Row145894.done (And.intro Row145895.done (And.intro Row145896.done (Row145897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145898.done (And.intro Row145899.done (And.intro Row145900.done (And.intro Row145901.done (And.intro Row145902.done (And.intro Row145903.done (And.intro Row145904.done (And.intro Row145905.done (And.intro Row145906.done (Row145907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145908.done (And.intro Row145909.done (And.intro Row145910.done (And.intro Row145911.done (And.intro Row145912.done (And.intro Row145913.done (And.intro Row145914.done (And.intro Row145915.done (And.intro Row145916.done (Row145917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145918.done (And.intro Row145919.done (And.intro Row145920.done (And.intro Row145921.done (And.intro Row145922.done (And.intro Row145923.done (And.intro Row145924.done (And.intro Row145925.done (And.intro Row145926.done (Row145927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145928.done (And.intro Row145929.done (And.intro Row145930.done (And.intro Row145931.done (And.intro Row145932.done (And.intro Row145933.done (And.intro Row145934.done (And.intro Row145935.done (And.intro Row145936.done (Row145937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row145938.done (And.intro Row145939.done (And.intro Row145940.done (And.intro Row145941.done (And.intro Row145942.done (And.intro Row145943.done (And.intro Row145944.done (And.intro Row145945.done (And.intro Row145946.done (Row145947.done)))))))))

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
end Elkies28.ScalarShards.G123
