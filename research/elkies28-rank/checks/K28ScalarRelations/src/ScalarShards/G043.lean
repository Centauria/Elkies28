import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q019
import roots.K28Q020

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G043
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem125 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C125.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem126 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C126.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inl (Or.inr h)))))))))))))

private lemma mem127 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C127.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N001.rawData,
    Elkies28.K28T00N015.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr h))))))))))))

private lemma mem128 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C128.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N016.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))))))))))

namespace Row137848
local instance : Fact (Nat.Prime 288527) := ⟨Elkies28.K28Q019.datum111.prime⟩
noncomputable def split : SplitData 288527 where
  t0 := Elkies28.K28Q019.datum111.translatedRoot
  t1 := Elkies28.K28Q019.datum112.translatedRoot
  t2 := Elkies28.K28Q019.datum113.translatedRoot
  exponent := Elkies28.K28Q019.datum111.exponent
  root0 := Elkies28.K28Q019.datum111.root
  root1 := Elkies28.K28Q019.datum112.root
  root2 := Elkies28.K28Q019.datum113.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25128, by decide⟩ ⟨25129, by decide⟩ ⟨25130, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137848) = [(25128, 2), (25129, 2), (25130, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum111 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum112 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum113 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum111 (mem125 Elkies28.K28Q019.datum111 hm0) ⟨25128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum112 (mem125 Elkies28.K28Q019.datum112 hm1) ⟨25129, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum113 (mem125 Elkies28.K28Q019.datum113 hm2) ⟨25130, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137848

namespace Row137849
local instance : Fact (Nat.Prime 288731) := ⟨Elkies28.K28Q019.datum125.prime⟩
noncomputable def split : SplitData 288731 where
  t0 := Elkies28.K28Q019.datum125.translatedRoot
  t1 := Elkies28.K28Q019.datum126.translatedRoot
  t2 := Elkies28.K28Q019.datum127.translatedRoot
  exponent := Elkies28.K28Q019.datum125.exponent
  root0 := Elkies28.K28Q019.datum125.root
  root1 := Elkies28.K28Q019.datum126.root
  root2 := Elkies28.K28Q019.datum127.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25142, by decide⟩ ⟨25143, by decide⟩ ⟨25144, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137849) = [(25142, 2), (25143, 2), (25144, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum125 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum126 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum127 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum125 (mem125 Elkies28.K28Q019.datum125 hm0) ⟨25142, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum126 (mem125 Elkies28.K28Q019.datum126 hm1) ⟨25143, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum127 (mem125 Elkies28.K28Q019.datum127 hm2) ⟨25144, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137849

namespace Row137850
local instance : Fact (Nat.Prime 288833) := ⟨Elkies28.K28Q019.datum132.prime⟩
noncomputable def split : SplitData 288833 where
  t0 := Elkies28.K28Q019.datum132.translatedRoot
  t1 := Elkies28.K28Q019.datum133.translatedRoot
  t2 := Elkies28.K28Q019.datum134.translatedRoot
  exponent := Elkies28.K28Q019.datum132.exponent
  root0 := Elkies28.K28Q019.datum132.root
  root1 := Elkies28.K28Q019.datum133.root
  root2 := Elkies28.K28Q019.datum134.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25149, by decide⟩ ⟨25150, by decide⟩ ⟨25151, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137850) = [(25149, 2), (25150, 2), (25151, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum132 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum133 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum134 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum132 (mem125 Elkies28.K28Q019.datum132 hm0) ⟨25149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum133 (mem125 Elkies28.K28Q019.datum133 hm1) ⟨25150, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum134 (mem125 Elkies28.K28Q019.datum134 hm2) ⟨25151, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137850

namespace Row137851
local instance : Fact (Nat.Prime 288839) := ⟨Elkies28.K28Q019.datum135.prime⟩
noncomputable def split : SplitData 288839 where
  t0 := Elkies28.K28Q019.datum135.translatedRoot
  t1 := Elkies28.K28Q019.datum136.translatedRoot
  t2 := Elkies28.K28Q019.datum137.translatedRoot
  exponent := Elkies28.K28Q019.datum135.exponent
  root0 := Elkies28.K28Q019.datum135.root
  root1 := Elkies28.K28Q019.datum136.root
  root2 := Elkies28.K28Q019.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25152, by decide⟩ ⟨25153, by decide⟩ ⟨25154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137851) = [(25152, 2), (25153, 2), (25154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum135 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum136 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum137 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum135 (mem125 Elkies28.K28Q019.datum135 hm0) ⟨25152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum136 (mem125 Elkies28.K28Q019.datum136 hm1) ⟨25153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum137 (mem125 Elkies28.K28Q019.datum137 hm2) ⟨25154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137851

namespace Row137852
local instance : Fact (Nat.Prime 288929) := ⟨Elkies28.K28Q019.datum142.prime⟩
noncomputable def split : SplitData 288929 where
  t0 := Elkies28.K28Q019.datum142.translatedRoot
  t1 := Elkies28.K28Q019.datum143.translatedRoot
  t2 := Elkies28.K28Q019.datum144.translatedRoot
  exponent := Elkies28.K28Q019.datum142.exponent
  root0 := Elkies28.K28Q019.datum142.root
  root1 := Elkies28.K28Q019.datum143.root
  root2 := Elkies28.K28Q019.datum144.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25159, by decide⟩ ⟨25160, by decide⟩ ⟨25161, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137852) = [(25159, 2), (25160, 2), (25161, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum142 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum143 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum144 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum142 (mem125 Elkies28.K28Q019.datum142 hm0) ⟨25159, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum143 (mem125 Elkies28.K28Q019.datum143 hm1) ⟨25160, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum144 (mem125 Elkies28.K28Q019.datum144 hm2) ⟨25161, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137852

namespace Row137853
local instance : Fact (Nat.Prime 289099) := ⟨Elkies28.K28Q019.datum157.prime⟩
noncomputable def split : SplitData 289099 where
  t0 := Elkies28.K28Q019.datum157.translatedRoot
  t1 := Elkies28.K28Q019.datum158.translatedRoot
  t2 := Elkies28.K28Q019.datum159.translatedRoot
  exponent := Elkies28.K28Q019.datum157.exponent
  root0 := Elkies28.K28Q019.datum157.root
  root1 := Elkies28.K28Q019.datum158.root
  root2 := Elkies28.K28Q019.datum159.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25174, by decide⟩ ⟨25175, by decide⟩ ⟨25176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137853) = [(25174, 2), (25175, 2), (25176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum157 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum158 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum159 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum157 (mem125 Elkies28.K28Q019.datum157 hm0) ⟨25174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum158 (mem125 Elkies28.K28Q019.datum158 hm1) ⟨25175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum159 (mem125 Elkies28.K28Q019.datum159 hm2) ⟨25176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137853

namespace Row137854
local instance : Fact (Nat.Prime 289241) := ⟨Elkies28.K28Q019.datum168.prime⟩
noncomputable def split : SplitData 289241 where
  t0 := Elkies28.K28Q019.datum168.translatedRoot
  t1 := Elkies28.K28Q019.datum169.translatedRoot
  t2 := Elkies28.K28Q019.datum170.translatedRoot
  exponent := Elkies28.K28Q019.datum168.exponent
  root0 := Elkies28.K28Q019.datum168.root
  root1 := Elkies28.K28Q019.datum169.root
  root2 := Elkies28.K28Q019.datum170.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25185, by decide⟩ ⟨25186, by decide⟩ ⟨25187, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137854) = [(25185, 2), (25186, 2), (25187, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum168 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum169 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum170 ∈ Elkies28.K28C125.rawData := by simp [Elkies28.K28C125.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum168 (mem125 Elkies28.K28Q019.datum168 hm0) ⟨25185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum169 (mem125 Elkies28.K28Q019.datum169 hm1) ⟨25186, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum170 (mem125 Elkies28.K28Q019.datum170 hm2) ⟨25187, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137854

namespace Row137855
local instance : Fact (Nat.Prime 289477) := ⟨Elkies28.K28Q019.datum184.prime⟩
noncomputable def split : SplitData 289477 where
  t0 := Elkies28.K28Q019.datum184.translatedRoot
  t1 := Elkies28.K28Q019.datum185.translatedRoot
  t2 := Elkies28.K28Q019.datum186.translatedRoot
  exponent := Elkies28.K28Q019.datum184.exponent
  root0 := Elkies28.K28Q019.datum184.root
  root1 := Elkies28.K28Q019.datum185.root
  root2 := Elkies28.K28Q019.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25201, by decide⟩ ⟨25202, by decide⟩ ⟨25203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137855) = [(25201, 2), (25202, 2), (25203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum184 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum185 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum186 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum184 (mem126 Elkies28.K28Q019.datum184 hm0) ⟨25201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum185 (mem126 Elkies28.K28Q019.datum185 hm1) ⟨25202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum186 (mem126 Elkies28.K28Q019.datum186 hm2) ⟨25203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137855

namespace Row137856
local instance : Fact (Nat.Prime 289603) := ⟨Elkies28.K28Q019.datum191.prime⟩
noncomputable def split : SplitData 289603 where
  t0 := Elkies28.K28Q019.datum191.translatedRoot
  t1 := Elkies28.K28Q019.datum192.translatedRoot
  t2 := Elkies28.K28Q019.datum193.translatedRoot
  exponent := Elkies28.K28Q019.datum191.exponent
  root0 := Elkies28.K28Q019.datum191.root
  root1 := Elkies28.K28Q019.datum192.root
  root2 := Elkies28.K28Q019.datum193.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25208, by decide⟩ ⟨25209, by decide⟩ ⟨25210, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137856) = [(25208, 2), (25209, 2), (25210, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum191 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum192 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum193 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum191 (mem126 Elkies28.K28Q019.datum191 hm0) ⟨25208, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum192 (mem126 Elkies28.K28Q019.datum192 hm1) ⟨25209, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum193 (mem126 Elkies28.K28Q019.datum193 hm2) ⟨25210, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137856

namespace Row137857
local instance : Fact (Nat.Prime 289643) := ⟨Elkies28.K28Q019.datum196.prime⟩
noncomputable def split : SplitData 289643 where
  t0 := Elkies28.K28Q019.datum196.translatedRoot
  t1 := Elkies28.K28Q019.datum197.translatedRoot
  t2 := Elkies28.K28Q019.datum198.translatedRoot
  exponent := Elkies28.K28Q019.datum196.exponent
  root0 := Elkies28.K28Q019.datum196.root
  root1 := Elkies28.K28Q019.datum197.root
  root2 := Elkies28.K28Q019.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25213, by decide⟩ ⟨25214, by decide⟩ ⟨25215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137857) = [(25213, 2), (25214, 2), (25215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum196 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum197 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum198 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum196 (mem126 Elkies28.K28Q019.datum196 hm0) ⟨25213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum197 (mem126 Elkies28.K28Q019.datum197 hm1) ⟨25214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum198 (mem126 Elkies28.K28Q019.datum198 hm2) ⟨25215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137857

namespace Row137858
local instance : Fact (Nat.Prime 289717) := ⟨Elkies28.K28Q019.datum201.prime⟩
noncomputable def split : SplitData 289717 where
  t0 := Elkies28.K28Q019.datum201.translatedRoot
  t1 := Elkies28.K28Q019.datum202.translatedRoot
  t2 := Elkies28.K28Q019.datum203.translatedRoot
  exponent := Elkies28.K28Q019.datum201.exponent
  root0 := Elkies28.K28Q019.datum201.root
  root1 := Elkies28.K28Q019.datum202.root
  root2 := Elkies28.K28Q019.datum203.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25218, by decide⟩ ⟨25219, by decide⟩ ⟨25220, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137858) = [(25218, 2), (25219, 2), (25220, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum201 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum202 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum203 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum201 (mem126 Elkies28.K28Q019.datum201 hm0) ⟨25218, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum202 (mem126 Elkies28.K28Q019.datum202 hm1) ⟨25219, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum203 (mem126 Elkies28.K28Q019.datum203 hm2) ⟨25220, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137858

namespace Row137859
local instance : Fact (Nat.Prime 289789) := ⟨Elkies28.K28Q019.datum209.prime⟩
noncomputable def split : SplitData 289789 where
  t0 := Elkies28.K28Q019.datum209.translatedRoot
  t1 := Elkies28.K28Q019.datum210.translatedRoot
  t2 := Elkies28.K28Q019.datum211.translatedRoot
  exponent := Elkies28.K28Q019.datum209.exponent
  root0 := Elkies28.K28Q019.datum209.root
  root1 := Elkies28.K28Q019.datum210.root
  root2 := Elkies28.K28Q019.datum211.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25226, by decide⟩ ⟨25227, by decide⟩ ⟨25228, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137859) = [(25226, 2), (25227, 2), (25228, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum209 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum210 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum211 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum209 (mem126 Elkies28.K28Q019.datum209 hm0) ⟨25226, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum210 (mem126 Elkies28.K28Q019.datum210 hm1) ⟨25227, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum211 (mem126 Elkies28.K28Q019.datum211 hm2) ⟨25228, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137859

namespace Row137860
local instance : Fact (Nat.Prime 289889) := ⟨Elkies28.K28Q019.datum215.prime⟩
noncomputable def split : SplitData 289889 where
  t0 := Elkies28.K28Q019.datum215.translatedRoot
  t1 := Elkies28.K28Q019.datum216.translatedRoot
  t2 := Elkies28.K28Q019.datum217.translatedRoot
  exponent := Elkies28.K28Q019.datum215.exponent
  root0 := Elkies28.K28Q019.datum215.root
  root1 := Elkies28.K28Q019.datum216.root
  root2 := Elkies28.K28Q019.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25232, by decide⟩ ⟨25233, by decide⟩ ⟨25234, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137860) = [(25232, 2), (25233, 2), (25234, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum215 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum216 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum217 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum215 (mem126 Elkies28.K28Q019.datum215 hm0) ⟨25232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum216 (mem126 Elkies28.K28Q019.datum216 hm1) ⟨25233, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum217 (mem126 Elkies28.K28Q019.datum217 hm2) ⟨25234, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137860

namespace Row137861
local instance : Fact (Nat.Prime 289937) := ⟨Elkies28.K28Q019.datum219.prime⟩
noncomputable def split : SplitData 289937 where
  t0 := Elkies28.K28Q019.datum219.translatedRoot
  t1 := Elkies28.K28Q019.datum220.translatedRoot
  t2 := Elkies28.K28Q019.datum221.translatedRoot
  exponent := Elkies28.K28Q019.datum219.exponent
  root0 := Elkies28.K28Q019.datum219.root
  root1 := Elkies28.K28Q019.datum220.root
  root2 := Elkies28.K28Q019.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25236, by decide⟩ ⟨25237, by decide⟩ ⟨25238, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137861) = [(25236, 2), (25237, 2), (25238, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum219 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum220 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum221 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum219 (mem126 Elkies28.K28Q019.datum219 hm0) ⟨25236, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum220 (mem126 Elkies28.K28Q019.datum220 hm1) ⟨25237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum221 (mem126 Elkies28.K28Q019.datum221 hm2) ⟨25238, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137861

namespace Row137862
local instance : Fact (Nat.Prime 289951) := ⟨Elkies28.K28Q019.datum222.prime⟩
noncomputable def split : SplitData 289951 where
  t0 := Elkies28.K28Q019.datum222.translatedRoot
  t1 := Elkies28.K28Q019.datum223.translatedRoot
  t2 := Elkies28.K28Q019.datum224.translatedRoot
  exponent := Elkies28.K28Q019.datum222.exponent
  root0 := Elkies28.K28Q019.datum222.root
  root1 := Elkies28.K28Q019.datum223.root
  root2 := Elkies28.K28Q019.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25239, by decide⟩ ⟨25240, by decide⟩ ⟨25241, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137862) = [(25239, 2), (25240, 2), (25241, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum222 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum223 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum224 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum222 (mem126 Elkies28.K28Q019.datum222 hm0) ⟨25239, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum223 (mem126 Elkies28.K28Q019.datum223 hm1) ⟨25240, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum224 (mem126 Elkies28.K28Q019.datum224 hm2) ⟨25241, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137862

namespace Row137863
local instance : Fact (Nat.Prime 290021) := ⟨Elkies28.K28Q019.datum227.prime⟩
noncomputable def split : SplitData 290021 where
  t0 := Elkies28.K28Q019.datum227.translatedRoot
  t1 := Elkies28.K28Q019.datum228.translatedRoot
  t2 := Elkies28.K28Q019.datum229.translatedRoot
  exponent := Elkies28.K28Q019.datum227.exponent
  root0 := Elkies28.K28Q019.datum227.root
  root1 := Elkies28.K28Q019.datum228.root
  root2 := Elkies28.K28Q019.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25244, by decide⟩ ⟨25245, by decide⟩ ⟨25246, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137863) = [(25244, 2), (25245, 2), (25246, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum227 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum228 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum229 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum227 (mem126 Elkies28.K28Q019.datum227 hm0) ⟨25244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum228 (mem126 Elkies28.K28Q019.datum228 hm1) ⟨25245, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum229 (mem126 Elkies28.K28Q019.datum229 hm2) ⟨25246, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137863

namespace Row137864
local instance : Fact (Nat.Prime 290083) := ⟨Elkies28.K28Q019.datum236.prime⟩
noncomputable def split : SplitData 290083 where
  t0 := Elkies28.K28Q019.datum236.translatedRoot
  t1 := Elkies28.K28Q019.datum237.translatedRoot
  t2 := Elkies28.K28Q019.datum238.translatedRoot
  exponent := Elkies28.K28Q019.datum236.exponent
  root0 := Elkies28.K28Q019.datum236.root
  root1 := Elkies28.K28Q019.datum237.root
  root2 := Elkies28.K28Q019.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25253, by decide⟩ ⟨25254, by decide⟩ ⟨25255, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137864) = [(25253, 2), (25254, 2), (25255, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum236 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum237 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum238 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum236 (mem126 Elkies28.K28Q019.datum236 hm0) ⟨25253, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum237 (mem126 Elkies28.K28Q019.datum237 hm1) ⟨25254, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum238 (mem126 Elkies28.K28Q019.datum238 hm2) ⟨25255, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137864

namespace Row137865
local instance : Fact (Nat.Prime 290189) := ⟨Elkies28.K28Q019.datum243.prime⟩
noncomputable def split : SplitData 290189 where
  t0 := Elkies28.K28Q019.datum243.translatedRoot
  t1 := Elkies28.K28Q019.datum244.translatedRoot
  t2 := Elkies28.K28Q019.datum245.translatedRoot
  exponent := Elkies28.K28Q019.datum243.exponent
  root0 := Elkies28.K28Q019.datum243.root
  root1 := Elkies28.K28Q019.datum244.root
  root2 := Elkies28.K28Q019.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25260, by decide⟩ ⟨25261, by decide⟩ ⟨25262, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137865) = [(25260, 2), (25261, 2), (25262, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum243 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum244 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum245 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum243 (mem126 Elkies28.K28Q019.datum243 hm0) ⟨25260, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum244 (mem126 Elkies28.K28Q019.datum244 hm1) ⟨25261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum245 (mem126 Elkies28.K28Q019.datum245 hm2) ⟨25262, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137865

namespace Row137866
local instance : Fact (Nat.Prime 290233) := ⟨Elkies28.K28Q019.datum249.prime⟩
noncomputable def split : SplitData 290233 where
  t0 := Elkies28.K28Q019.datum249.translatedRoot
  t1 := Elkies28.K28Q019.datum250.translatedRoot
  t2 := Elkies28.K28Q019.datum251.translatedRoot
  exponent := Elkies28.K28Q019.datum249.exponent
  root0 := Elkies28.K28Q019.datum249.root
  root1 := Elkies28.K28Q019.datum250.root
  root2 := Elkies28.K28Q019.datum251.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25266, by decide⟩ ⟨25267, by decide⟩ ⟨25268, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137866) = [(25266, 2), (25267, 2), (25268, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum249 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum250 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum251 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum249 (mem126 Elkies28.K28Q019.datum249 hm0) ⟨25266, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum250 (mem126 Elkies28.K28Q019.datum250 hm1) ⟨25267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum251 (mem126 Elkies28.K28Q019.datum251 hm2) ⟨25268, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137866

namespace Row137867
local instance : Fact (Nat.Prime 290489) := ⟨Elkies28.K28Q019.datum266.prime⟩
noncomputable def split : SplitData 290489 where
  t0 := Elkies28.K28Q019.datum266.translatedRoot
  t1 := Elkies28.K28Q019.datum267.translatedRoot
  t2 := Elkies28.K28Q019.datum268.translatedRoot
  exponent := Elkies28.K28Q019.datum266.exponent
  root0 := Elkies28.K28Q019.datum266.root
  root1 := Elkies28.K28Q019.datum267.root
  root2 := Elkies28.K28Q019.datum268.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25283, by decide⟩ ⟨25284, by decide⟩ ⟨25285, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137867) = [(25283, 2), (25284, 2), (25285, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum266 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum267 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum268 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum266 (mem126 Elkies28.K28Q019.datum266 hm0) ⟨25283, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum267 (mem126 Elkies28.K28Q019.datum267 hm1) ⟨25284, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum268 (mem126 Elkies28.K28Q019.datum268 hm2) ⟨25285, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137867

namespace Row137868
local instance : Fact (Nat.Prime 290497) := ⟨Elkies28.K28Q019.datum269.prime⟩
noncomputable def split : SplitData 290497 where
  t0 := Elkies28.K28Q019.datum269.translatedRoot
  t1 := Elkies28.K28Q019.datum270.translatedRoot
  t2 := Elkies28.K28Q019.datum271.translatedRoot
  exponent := Elkies28.K28Q019.datum269.exponent
  root0 := Elkies28.K28Q019.datum269.root
  root1 := Elkies28.K28Q019.datum270.root
  root2 := Elkies28.K28Q019.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25286, by decide⟩ ⟨25287, by decide⟩ ⟨25288, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137868) = [(25286, 2), (25287, 2), (25288, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum269 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum270 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum271 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum269 (mem126 Elkies28.K28Q019.datum269 hm0) ⟨25286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum270 (mem126 Elkies28.K28Q019.datum270 hm1) ⟨25287, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum271 (mem126 Elkies28.K28Q019.datum271 hm2) ⟨25288, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137868

namespace Row137869
local instance : Fact (Nat.Prime 290531) := ⟨Elkies28.K28Q019.datum272.prime⟩
noncomputable def split : SplitData 290531 where
  t0 := Elkies28.K28Q019.datum272.translatedRoot
  t1 := Elkies28.K28Q019.datum273.translatedRoot
  t2 := Elkies28.K28Q019.datum274.translatedRoot
  exponent := Elkies28.K28Q019.datum272.exponent
  root0 := Elkies28.K28Q019.datum272.root
  root1 := Elkies28.K28Q019.datum273.root
  root2 := Elkies28.K28Q019.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25289, by decide⟩ ⟨25290, by decide⟩ ⟨25291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137869) = [(25289, 2), (25290, 2), (25291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum272 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum273 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum274 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum272 (mem126 Elkies28.K28Q019.datum272 hm0) ⟨25289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum273 (mem126 Elkies28.K28Q019.datum273 hm1) ⟨25290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum274 (mem126 Elkies28.K28Q019.datum274 hm2) ⟨25291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137869

namespace Row137870
local instance : Fact (Nat.Prime 290539) := ⟨Elkies28.K28Q019.datum276.prime⟩
noncomputable def split : SplitData 290539 where
  t0 := Elkies28.K28Q019.datum276.translatedRoot
  t1 := Elkies28.K28Q019.datum277.translatedRoot
  t2 := Elkies28.K28Q019.datum278.translatedRoot
  exponent := Elkies28.K28Q019.datum276.exponent
  root0 := Elkies28.K28Q019.datum276.root
  root1 := Elkies28.K28Q019.datum277.root
  root2 := Elkies28.K28Q019.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25293, by decide⟩ ⟨25294, by decide⟩ ⟨25295, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137870) = [(25293, 2), (25294, 2), (25295, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum276 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum277 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum278 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum276 (mem126 Elkies28.K28Q019.datum276 hm0) ⟨25293, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum277 (mem126 Elkies28.K28Q019.datum277 hm1) ⟨25294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum278 (mem126 Elkies28.K28Q019.datum278 hm2) ⟨25295, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137870

namespace Row137871
local instance : Fact (Nat.Prime 290557) := ⟨Elkies28.K28Q019.datum279.prime⟩
noncomputable def split : SplitData 290557 where
  t0 := Elkies28.K28Q019.datum279.translatedRoot
  t1 := Elkies28.K28Q019.datum280.translatedRoot
  t2 := Elkies28.K28Q019.datum281.translatedRoot
  exponent := Elkies28.K28Q019.datum279.exponent
  root0 := Elkies28.K28Q019.datum279.root
  root1 := Elkies28.K28Q019.datum280.root
  root2 := Elkies28.K28Q019.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25296, by decide⟩ ⟨25297, by decide⟩ ⟨25298, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137871) = [(25296, 2), (25297, 2), (25298, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum279 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum280 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum281 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum279 (mem126 Elkies28.K28Q019.datum279 hm0) ⟨25296, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum280 (mem126 Elkies28.K28Q019.datum280 hm1) ⟨25297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum281 (mem126 Elkies28.K28Q019.datum281 hm2) ⟨25298, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137871

namespace Row137872
local instance : Fact (Nat.Prime 290597) := ⟨Elkies28.K28Q019.datum283.prime⟩
noncomputable def split : SplitData 290597 where
  t0 := Elkies28.K28Q019.datum283.translatedRoot
  t1 := Elkies28.K28Q019.datum284.translatedRoot
  t2 := Elkies28.K28Q019.datum285.translatedRoot
  exponent := Elkies28.K28Q019.datum283.exponent
  root0 := Elkies28.K28Q019.datum283.root
  root1 := Elkies28.K28Q019.datum284.root
  root2 := Elkies28.K28Q019.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25300, by decide⟩ ⟨25301, by decide⟩ ⟨25302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137872) = [(25300, 2), (25301, 2), (25302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum283 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum284 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum285 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum283 (mem126 Elkies28.K28Q019.datum283 hm0) ⟨25300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum284 (mem126 Elkies28.K28Q019.datum284 hm1) ⟨25301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum285 (mem126 Elkies28.K28Q019.datum285 hm2) ⟨25302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137872

namespace Row137873
local instance : Fact (Nat.Prime 290617) := ⟨Elkies28.K28Q019.datum287.prime⟩
noncomputable def split : SplitData 290617 where
  t0 := Elkies28.K28Q019.datum287.translatedRoot
  t1 := Elkies28.K28Q019.datum288.translatedRoot
  t2 := Elkies28.K28Q019.datum289.translatedRoot
  exponent := Elkies28.K28Q019.datum287.exponent
  root0 := Elkies28.K28Q019.datum287.root
  root1 := Elkies28.K28Q019.datum288.root
  root2 := Elkies28.K28Q019.datum289.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25304, by decide⟩ ⟨25305, by decide⟩ ⟨25306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137873) = [(25304, 2), (25305, 2), (25306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum287 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum288 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum289 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum287 (mem126 Elkies28.K28Q019.datum287 hm0) ⟨25304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum288 (mem126 Elkies28.K28Q019.datum288 hm1) ⟨25305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum289 (mem126 Elkies28.K28Q019.datum289 hm2) ⟨25306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137873

namespace Row137874
local instance : Fact (Nat.Prime 290669) := ⟨Elkies28.K28Q019.datum294.prime⟩
noncomputable def split : SplitData 290669 where
  t0 := Elkies28.K28Q019.datum294.translatedRoot
  t1 := Elkies28.K28Q019.datum295.translatedRoot
  t2 := Elkies28.K28Q019.datum296.translatedRoot
  exponent := Elkies28.K28Q019.datum294.exponent
  root0 := Elkies28.K28Q019.datum294.root
  root1 := Elkies28.K28Q019.datum295.root
  root2 := Elkies28.K28Q019.datum296.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25311, by decide⟩ ⟨25312, by decide⟩ ⟨25313, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137874) = [(25311, 2), (25312, 2), (25313, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum294 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum295 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum296 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum294 (mem126 Elkies28.K28Q019.datum294 hm0) ⟨25311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum295 (mem126 Elkies28.K28Q019.datum295 hm1) ⟨25312, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum296 (mem126 Elkies28.K28Q019.datum296 hm2) ⟨25313, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137874

namespace Row137875
local instance : Fact (Nat.Prime 290791) := ⟨Elkies28.K28Q019.datum300.prime⟩
noncomputable def split : SplitData 290791 where
  t0 := Elkies28.K28Q019.datum300.translatedRoot
  t1 := Elkies28.K28Q019.datum301.translatedRoot
  t2 := Elkies28.K28Q019.datum302.translatedRoot
  exponent := Elkies28.K28Q019.datum300.exponent
  root0 := Elkies28.K28Q019.datum300.root
  root1 := Elkies28.K28Q019.datum301.root
  root2 := Elkies28.K28Q019.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25317, by decide⟩ ⟨25318, by decide⟩ ⟨25319, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137875) = [(25317, 2), (25318, 2), (25319, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum300 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum301 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum302 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum300 (mem126 Elkies28.K28Q019.datum300 hm0) ⟨25317, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum301 (mem126 Elkies28.K28Q019.datum301 hm1) ⟨25318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum302 (mem126 Elkies28.K28Q019.datum302 hm2) ⟨25319, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137875

namespace Row137876
local instance : Fact (Nat.Prime 290821) := ⟨Elkies28.K28Q019.datum303.prime⟩
noncomputable def split : SplitData 290821 where
  t0 := Elkies28.K28Q019.datum303.translatedRoot
  t1 := Elkies28.K28Q019.datum304.translatedRoot
  t2 := Elkies28.K28Q019.datum305.translatedRoot
  exponent := Elkies28.K28Q019.datum303.exponent
  root0 := Elkies28.K28Q019.datum303.root
  root1 := Elkies28.K28Q019.datum304.root
  root2 := Elkies28.K28Q019.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25320, by decide⟩ ⟨25321, by decide⟩ ⟨25322, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137876) = [(25320, 2), (25321, 2), (25322, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum303 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum304 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum305 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum303 (mem126 Elkies28.K28Q019.datum303 hm0) ⟨25320, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum304 (mem126 Elkies28.K28Q019.datum304 hm1) ⟨25321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum305 (mem126 Elkies28.K28Q019.datum305 hm2) ⟨25322, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137876

namespace Row137877
local instance : Fact (Nat.Prime 290879) := ⟨Elkies28.K28Q019.datum310.prime⟩
noncomputable def split : SplitData 290879 where
  t0 := Elkies28.K28Q019.datum310.translatedRoot
  t1 := Elkies28.K28Q019.datum311.translatedRoot
  t2 := Elkies28.K28Q019.datum312.translatedRoot
  exponent := Elkies28.K28Q019.datum310.exponent
  root0 := Elkies28.K28Q019.datum310.root
  root1 := Elkies28.K28Q019.datum311.root
  root2 := Elkies28.K28Q019.datum312.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25327, by decide⟩ ⟨25328, by decide⟩ ⟨25329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137877) = [(25327, 2), (25328, 2), (25329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum310 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum311 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum312 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum310 (mem126 Elkies28.K28Q019.datum310 hm0) ⟨25327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum311 (mem126 Elkies28.K28Q019.datum311 hm1) ⟨25328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum312 (mem126 Elkies28.K28Q019.datum312 hm2) ⟨25329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137877

namespace Row137878
local instance : Fact (Nat.Prime 291043) := ⟨Elkies28.K28Q019.datum320.prime⟩
noncomputable def split : SplitData 291043 where
  t0 := Elkies28.K28Q019.datum320.translatedRoot
  t1 := Elkies28.K28Q019.datum321.translatedRoot
  t2 := Elkies28.K28Q019.datum322.translatedRoot
  exponent := Elkies28.K28Q019.datum320.exponent
  root0 := Elkies28.K28Q019.datum320.root
  root1 := Elkies28.K28Q019.datum321.root
  root2 := Elkies28.K28Q019.datum322.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25337, by decide⟩ ⟨25338, by decide⟩ ⟨25339, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137878) = [(25337, 2), (25338, 2), (25339, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum320 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum321 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum322 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum320 (mem126 Elkies28.K28Q019.datum320 hm0) ⟨25337, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum321 (mem126 Elkies28.K28Q019.datum321 hm1) ⟨25338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum322 (mem126 Elkies28.K28Q019.datum322 hm2) ⟨25339, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137878

namespace Row137879
local instance : Fact (Nat.Prime 291143) := ⟨Elkies28.K28Q019.datum326.prime⟩
noncomputable def split : SplitData 291143 where
  t0 := Elkies28.K28Q019.datum326.translatedRoot
  t1 := Elkies28.K28Q019.datum327.translatedRoot
  t2 := Elkies28.K28Q019.datum328.translatedRoot
  exponent := Elkies28.K28Q019.datum326.exponent
  root0 := Elkies28.K28Q019.datum326.root
  root1 := Elkies28.K28Q019.datum327.root
  root2 := Elkies28.K28Q019.datum328.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25343, by decide⟩ ⟨25344, by decide⟩ ⟨25345, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137879) = [(25343, 2), (25344, 2), (25345, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum326 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum327 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum328 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum326 (mem126 Elkies28.K28Q019.datum326 hm0) ⟨25343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum327 (mem126 Elkies28.K28Q019.datum327 hm1) ⟨25344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum328 (mem126 Elkies28.K28Q019.datum328 hm2) ⟨25345, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137879

namespace Row137880
local instance : Fact (Nat.Prime 291299) := ⟨Elkies28.K28Q019.datum337.prime⟩
noncomputable def split : SplitData 291299 where
  t0 := Elkies28.K28Q019.datum337.translatedRoot
  t1 := Elkies28.K28Q019.datum338.translatedRoot
  t2 := Elkies28.K28Q019.datum339.translatedRoot
  exponent := Elkies28.K28Q019.datum337.exponent
  root0 := Elkies28.K28Q019.datum337.root
  root1 := Elkies28.K28Q019.datum338.root
  root2 := Elkies28.K28Q019.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25354, by decide⟩ ⟨25355, by decide⟩ ⟨25356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137880) = [(25354, 2), (25355, 2), (25356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum337 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum338 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum339 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum337 (mem126 Elkies28.K28Q019.datum337 hm0) ⟨25354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum338 (mem126 Elkies28.K28Q019.datum338 hm1) ⟨25355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum339 (mem126 Elkies28.K28Q019.datum339 hm2) ⟨25356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137880

namespace Row137881
local instance : Fact (Nat.Prime 291367) := ⟨Elkies28.K28Q019.datum343.prime⟩
noncomputable def split : SplitData 291367 where
  t0 := Elkies28.K28Q019.datum343.translatedRoot
  t1 := Elkies28.K28Q019.datum344.translatedRoot
  t2 := Elkies28.K28Q019.datum345.translatedRoot
  exponent := Elkies28.K28Q019.datum343.exponent
  root0 := Elkies28.K28Q019.datum343.root
  root1 := Elkies28.K28Q019.datum344.root
  root2 := Elkies28.K28Q019.datum345.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25360, by decide⟩ ⟨25361, by decide⟩ ⟨25362, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137881) = [(25360, 2), (25361, 2), (25362, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum343 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum344 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum345 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum343 (mem126 Elkies28.K28Q019.datum343 hm0) ⟨25360, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum344 (mem126 Elkies28.K28Q019.datum344 hm1) ⟨25361, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum345 (mem126 Elkies28.K28Q019.datum345 hm2) ⟨25362, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137881

namespace Row137882
local instance : Fact (Nat.Prime 291373) := ⟨Elkies28.K28Q019.datum347.prime⟩
noncomputable def split : SplitData 291373 where
  t0 := Elkies28.K28Q019.datum347.translatedRoot
  t1 := Elkies28.K28Q019.datum348.translatedRoot
  t2 := Elkies28.K28Q019.datum349.translatedRoot
  exponent := Elkies28.K28Q019.datum347.exponent
  root0 := Elkies28.K28Q019.datum347.root
  root1 := Elkies28.K28Q019.datum348.root
  root2 := Elkies28.K28Q019.datum349.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25364, by decide⟩ ⟨25365, by decide⟩ ⟨25366, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137882) = [(25364, 2), (25365, 2), (25366, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum347 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum348 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum349 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum347 (mem126 Elkies28.K28Q019.datum347 hm0) ⟨25364, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum348 (mem126 Elkies28.K28Q019.datum348 hm1) ⟨25365, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum349 (mem126 Elkies28.K28Q019.datum349 hm2) ⟨25366, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137882

namespace Row137883
local instance : Fact (Nat.Prime 291491) := ⟨Elkies28.K28Q019.datum353.prime⟩
noncomputable def split : SplitData 291491 where
  t0 := Elkies28.K28Q019.datum353.translatedRoot
  t1 := Elkies28.K28Q019.datum354.translatedRoot
  t2 := Elkies28.K28Q019.datum355.translatedRoot
  exponent := Elkies28.K28Q019.datum353.exponent
  root0 := Elkies28.K28Q019.datum353.root
  root1 := Elkies28.K28Q019.datum354.root
  root2 := Elkies28.K28Q019.datum355.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25370, by decide⟩ ⟨25371, by decide⟩ ⟨25372, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137883) = [(25370, 2), (25371, 2), (25372, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum353 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum354 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum355 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum353 (mem126 Elkies28.K28Q019.datum353 hm0) ⟨25370, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum354 (mem126 Elkies28.K28Q019.datum354 hm1) ⟨25371, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum355 (mem126 Elkies28.K28Q019.datum355 hm2) ⟨25372, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137883

namespace Row137884
local instance : Fact (Nat.Prime 291649) := ⟨Elkies28.K28Q019.datum362.prime⟩
noncomputable def split : SplitData 291649 where
  t0 := Elkies28.K28Q019.datum362.translatedRoot
  t1 := Elkies28.K28Q019.datum363.translatedRoot
  t2 := Elkies28.K28Q019.datum364.translatedRoot
  exponent := Elkies28.K28Q019.datum362.exponent
  root0 := Elkies28.K28Q019.datum362.root
  root1 := Elkies28.K28Q019.datum363.root
  root2 := Elkies28.K28Q019.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25379, by decide⟩ ⟨25380, by decide⟩ ⟨25381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137884) = [(25379, 2), (25380, 2), (25381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum362 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum363 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum364 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum362 (mem126 Elkies28.K28Q019.datum362 hm0) ⟨25379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum363 (mem126 Elkies28.K28Q019.datum363 hm1) ⟨25380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum364 (mem126 Elkies28.K28Q019.datum364 hm2) ⟨25381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137884

namespace Row137885
local instance : Fact (Nat.Prime 291701) := ⟨Elkies28.K28Q019.datum368.prime⟩
noncomputable def split : SplitData 291701 where
  t0 := Elkies28.K28Q019.datum368.translatedRoot
  t1 := Elkies28.K28Q019.datum369.translatedRoot
  t2 := Elkies28.K28Q019.datum370.translatedRoot
  exponent := Elkies28.K28Q019.datum368.exponent
  root0 := Elkies28.K28Q019.datum368.root
  root1 := Elkies28.K28Q019.datum369.root
  root2 := Elkies28.K28Q019.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25385, by decide⟩ ⟨25386, by decide⟩ ⟨25387, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137885) = [(25385, 2), (25386, 2), (25387, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum368 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum369 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum370 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum368 (mem126 Elkies28.K28Q019.datum368 hm0) ⟨25385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum369 (mem126 Elkies28.K28Q019.datum369 hm1) ⟨25386, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum370 (mem126 Elkies28.K28Q019.datum370 hm2) ⟨25387, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137885

namespace Row137886
local instance : Fact (Nat.Prime 291751) := ⟨Elkies28.K28Q019.datum373.prime⟩
noncomputable def split : SplitData 291751 where
  t0 := Elkies28.K28Q019.datum373.translatedRoot
  t1 := Elkies28.K28Q019.datum374.translatedRoot
  t2 := Elkies28.K28Q019.datum375.translatedRoot
  exponent := Elkies28.K28Q019.datum373.exponent
  root0 := Elkies28.K28Q019.datum373.root
  root1 := Elkies28.K28Q019.datum374.root
  root2 := Elkies28.K28Q019.datum375.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25390, by decide⟩ ⟨25391, by decide⟩ ⟨25392, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137886) = [(25390, 2), (25391, 2), (25392, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum373 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum374 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum375 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum373 (mem126 Elkies28.K28Q019.datum373 hm0) ⟨25390, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum374 (mem126 Elkies28.K28Q019.datum374 hm1) ⟨25391, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum375 (mem126 Elkies28.K28Q019.datum375 hm2) ⟨25392, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137886

namespace Row137887
local instance : Fact (Nat.Prime 291833) := ⟨Elkies28.K28Q019.datum379.prime⟩
noncomputable def split : SplitData 291833 where
  t0 := Elkies28.K28Q019.datum379.translatedRoot
  t1 := Elkies28.K28Q019.datum380.translatedRoot
  t2 := Elkies28.K28Q019.datum381.translatedRoot
  exponent := Elkies28.K28Q019.datum379.exponent
  root0 := Elkies28.K28Q019.datum379.root
  root1 := Elkies28.K28Q019.datum380.root
  root2 := Elkies28.K28Q019.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25396, by decide⟩ ⟨25397, by decide⟩ ⟨25398, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137887) = [(25396, 2), (25397, 2), (25398, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum379 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum380 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum381 ∈ Elkies28.K28C126.rawData := by simp [Elkies28.K28C126.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum379 (mem126 Elkies28.K28Q019.datum379 hm0) ⟨25396, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum380 (mem126 Elkies28.K28Q019.datum380 hm1) ⟨25397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum381 (mem126 Elkies28.K28Q019.datum381 hm2) ⟨25398, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137887

namespace Row137888
local instance : Fact (Nat.Prime 291857) := ⟨Elkies28.K28Q019.datum383.prime⟩
noncomputable def split : SplitData 291857 where
  t0 := Elkies28.K28Q019.datum383.translatedRoot
  t1 := Elkies28.K28Q019.datum384.translatedRoot
  t2 := Elkies28.K28Q019.datum385.translatedRoot
  exponent := Elkies28.K28Q019.datum383.exponent
  root0 := Elkies28.K28Q019.datum383.root
  root1 := Elkies28.K28Q019.datum384.root
  root2 := Elkies28.K28Q019.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25400, by decide⟩ ⟨25401, by decide⟩ ⟨25402, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137888) = [(25400, 2), (25401, 2), (25402, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum383 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum384 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum385 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum383 (mem127 Elkies28.K28Q019.datum383 hm0) ⟨25400, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum384 (mem127 Elkies28.K28Q019.datum384 hm1) ⟨25401, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum385 (mem127 Elkies28.K28Q019.datum385 hm2) ⟨25402, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137888

namespace Row137889
local instance : Fact (Nat.Prime 291971) := ⟨Elkies28.K28Q019.datum389.prime⟩
noncomputable def split : SplitData 291971 where
  t0 := Elkies28.K28Q019.datum389.translatedRoot
  t1 := Elkies28.K28Q019.datum390.translatedRoot
  t2 := Elkies28.K28Q019.datum391.translatedRoot
  exponent := Elkies28.K28Q019.datum389.exponent
  root0 := Elkies28.K28Q019.datum389.root
  root1 := Elkies28.K28Q019.datum390.root
  root2 := Elkies28.K28Q019.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25406, by decide⟩ ⟨25407, by decide⟩ ⟨25408, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137889) = [(25406, 2), (25407, 2), (25408, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum389 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum390 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum391 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum389 (mem127 Elkies28.K28Q019.datum389 hm0) ⟨25406, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum390 (mem127 Elkies28.K28Q019.datum390 hm1) ⟨25407, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum391 (mem127 Elkies28.K28Q019.datum391 hm2) ⟨25408, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137889

namespace Row137890
local instance : Fact (Nat.Prime 291997) := ⟨Elkies28.K28Q019.datum393.prime⟩
noncomputable def split : SplitData 291997 where
  t0 := Elkies28.K28Q019.datum393.translatedRoot
  t1 := Elkies28.K28Q019.datum394.translatedRoot
  t2 := Elkies28.K28Q019.datum395.translatedRoot
  exponent := Elkies28.K28Q019.datum393.exponent
  root0 := Elkies28.K28Q019.datum393.root
  root1 := Elkies28.K28Q019.datum394.root
  root2 := Elkies28.K28Q019.datum395.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25410, by decide⟩ ⟨25411, by decide⟩ ⟨25412, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137890) = [(25410, 2), (25411, 2), (25412, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum393 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum394 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum395 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum393 (mem127 Elkies28.K28Q019.datum393 hm0) ⟨25410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum394 (mem127 Elkies28.K28Q019.datum394 hm1) ⟨25411, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum395 (mem127 Elkies28.K28Q019.datum395 hm2) ⟨25412, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137890

namespace Row137891
local instance : Fact (Nat.Prime 292027) := ⟨Elkies28.K28Q019.datum397.prime⟩
noncomputable def split : SplitData 292027 where
  t0 := Elkies28.K28Q019.datum397.translatedRoot
  t1 := Elkies28.K28Q019.datum398.translatedRoot
  t2 := Elkies28.K28Q019.datum399.translatedRoot
  exponent := Elkies28.K28Q019.datum397.exponent
  root0 := Elkies28.K28Q019.datum397.root
  root1 := Elkies28.K28Q019.datum398.root
  root2 := Elkies28.K28Q019.datum399.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25414, by decide⟩ ⟨25415, by decide⟩ ⟨25416, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137891) = [(25414, 2), (25415, 2), (25416, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum397 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum398 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q019.datum399 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q019.datum397 (mem127 Elkies28.K28Q019.datum397 hm0) ⟨25414, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum398 (mem127 Elkies28.K28Q019.datum398 hm1) ⟨25415, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q019.datum399 (mem127 Elkies28.K28Q019.datum399 hm2) ⟨25416, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137891

namespace Row137892
local instance : Fact (Nat.Prime 292181) := ⟨Elkies28.K28Q020.datum007.prime⟩
noncomputable def split : SplitData 292181 where
  t0 := Elkies28.K28Q020.datum007.translatedRoot
  t1 := Elkies28.K28Q020.datum008.translatedRoot
  t2 := Elkies28.K28Q020.datum009.translatedRoot
  exponent := Elkies28.K28Q020.datum007.exponent
  root0 := Elkies28.K28Q020.datum007.root
  root1 := Elkies28.K28Q020.datum008.root
  root2 := Elkies28.K28Q020.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25424, by decide⟩ ⟨25425, by decide⟩ ⟨25426, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137892) = [(25424, 2), (25425, 2), (25426, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum007 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum008 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum009 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum007 (mem127 Elkies28.K28Q020.datum007 hm0) ⟨25424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum008 (mem127 Elkies28.K28Q020.datum008 hm1) ⟨25425, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum009 (mem127 Elkies28.K28Q020.datum009 hm2) ⟨25426, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137892

namespace Row137893
local instance : Fact (Nat.Prime 292667) := ⟨Elkies28.K28Q020.datum030.prime⟩
noncomputable def split : SplitData 292667 where
  t0 := Elkies28.K28Q020.datum030.translatedRoot
  t1 := Elkies28.K28Q020.datum031.translatedRoot
  t2 := Elkies28.K28Q020.datum032.translatedRoot
  exponent := Elkies28.K28Q020.datum030.exponent
  root0 := Elkies28.K28Q020.datum030.root
  root1 := Elkies28.K28Q020.datum031.root
  root2 := Elkies28.K28Q020.datum032.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25447, by decide⟩ ⟨25448, by decide⟩ ⟨25449, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137893) = [(25447, 2), (25448, 2), (25449, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum030 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum031 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum032 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum030 (mem127 Elkies28.K28Q020.datum030 hm0) ⟨25447, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum031 (mem127 Elkies28.K28Q020.datum031 hm1) ⟨25448, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum032 (mem127 Elkies28.K28Q020.datum032 hm2) ⟨25449, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137893

namespace Row137894
local instance : Fact (Nat.Prime 292703) := ⟨Elkies28.K28Q020.datum035.prime⟩
noncomputable def split : SplitData 292703 where
  t0 := Elkies28.K28Q020.datum035.translatedRoot
  t1 := Elkies28.K28Q020.datum036.translatedRoot
  t2 := Elkies28.K28Q020.datum037.translatedRoot
  exponent := Elkies28.K28Q020.datum035.exponent
  root0 := Elkies28.K28Q020.datum035.root
  root1 := Elkies28.K28Q020.datum036.root
  root2 := Elkies28.K28Q020.datum037.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25452, by decide⟩ ⟨25453, by decide⟩ ⟨25454, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137894) = [(25452, 2), (25453, 2), (25454, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum035 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum036 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum037 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum035 (mem127 Elkies28.K28Q020.datum035 hm0) ⟨25452, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum036 (mem127 Elkies28.K28Q020.datum036 hm1) ⟨25453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum037 (mem127 Elkies28.K28Q020.datum037 hm2) ⟨25454, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137894

namespace Row137895
local instance : Fact (Nat.Prime 292717) := ⟨Elkies28.K28Q020.datum038.prime⟩
noncomputable def split : SplitData 292717 where
  t0 := Elkies28.K28Q020.datum038.translatedRoot
  t1 := Elkies28.K28Q020.datum039.translatedRoot
  t2 := Elkies28.K28Q020.datum040.translatedRoot
  exponent := Elkies28.K28Q020.datum038.exponent
  root0 := Elkies28.K28Q020.datum038.root
  root1 := Elkies28.K28Q020.datum039.root
  root2 := Elkies28.K28Q020.datum040.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25455, by decide⟩ ⟨25456, by decide⟩ ⟨25457, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137895) = [(25455, 2), (25456, 2), (25457, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum038 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum039 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum040 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum038 (mem127 Elkies28.K28Q020.datum038 hm0) ⟨25455, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum039 (mem127 Elkies28.K28Q020.datum039 hm1) ⟨25456, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum040 (mem127 Elkies28.K28Q020.datum040 hm2) ⟨25457, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137895

namespace Row137896
local instance : Fact (Nat.Prime 292801) := ⟨Elkies28.K28Q020.datum043.prime⟩
noncomputable def split : SplitData 292801 where
  t0 := Elkies28.K28Q020.datum043.translatedRoot
  t1 := Elkies28.K28Q020.datum044.translatedRoot
  t2 := Elkies28.K28Q020.datum045.translatedRoot
  exponent := Elkies28.K28Q020.datum043.exponent
  root0 := Elkies28.K28Q020.datum043.root
  root1 := Elkies28.K28Q020.datum044.root
  root2 := Elkies28.K28Q020.datum045.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25460, by decide⟩ ⟨25461, by decide⟩ ⟨25462, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137896) = [(25460, 2), (25461, 2), (25462, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum043 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum044 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum045 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum043 (mem127 Elkies28.K28Q020.datum043 hm0) ⟨25460, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum044 (mem127 Elkies28.K28Q020.datum044 hm1) ⟨25461, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum045 (mem127 Elkies28.K28Q020.datum045 hm2) ⟨25462, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137896

namespace Row137897
local instance : Fact (Nat.Prime 292807) := ⟨Elkies28.K28Q020.datum046.prime⟩
noncomputable def split : SplitData 292807 where
  t0 := Elkies28.K28Q020.datum046.translatedRoot
  t1 := Elkies28.K28Q020.datum047.translatedRoot
  t2 := Elkies28.K28Q020.datum048.translatedRoot
  exponent := Elkies28.K28Q020.datum046.exponent
  root0 := Elkies28.K28Q020.datum046.root
  root1 := Elkies28.K28Q020.datum047.root
  root2 := Elkies28.K28Q020.datum048.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25463, by decide⟩ ⟨25464, by decide⟩ ⟨25465, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137897) = [(25463, 2), (25464, 2), (25465, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum046 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum047 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum048 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum046 (mem127 Elkies28.K28Q020.datum046 hm0) ⟨25463, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum047 (mem127 Elkies28.K28Q020.datum047 hm1) ⟨25464, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum048 (mem127 Elkies28.K28Q020.datum048 hm2) ⟨25465, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137897

namespace Row137898
local instance : Fact (Nat.Prime 292969) := ⟨Elkies28.K28Q020.datum054.prime⟩
noncomputable def split : SplitData 292969 where
  t0 := Elkies28.K28Q020.datum054.translatedRoot
  t1 := Elkies28.K28Q020.datum055.translatedRoot
  t2 := Elkies28.K28Q020.datum056.translatedRoot
  exponent := Elkies28.K28Q020.datum054.exponent
  root0 := Elkies28.K28Q020.datum054.root
  root1 := Elkies28.K28Q020.datum055.root
  root2 := Elkies28.K28Q020.datum056.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25471, by decide⟩ ⟨25472, by decide⟩ ⟨25473, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137898) = [(25471, 2), (25472, 2), (25473, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum054 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum055 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum056 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum054 (mem127 Elkies28.K28Q020.datum054 hm0) ⟨25471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum055 (mem127 Elkies28.K28Q020.datum055 hm1) ⟨25472, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum056 (mem127 Elkies28.K28Q020.datum056 hm2) ⟨25473, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137898

namespace Row137899
local instance : Fact (Nat.Prime 293129) := ⟨Elkies28.K28Q020.datum067.prime⟩
noncomputable def split : SplitData 293129 where
  t0 := Elkies28.K28Q020.datum067.translatedRoot
  t1 := Elkies28.K28Q020.datum068.translatedRoot
  t2 := Elkies28.K28Q020.datum069.translatedRoot
  exponent := Elkies28.K28Q020.datum067.exponent
  root0 := Elkies28.K28Q020.datum067.root
  root1 := Elkies28.K28Q020.datum068.root
  root2 := Elkies28.K28Q020.datum069.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25484, by decide⟩ ⟨25485, by decide⟩ ⟨25486, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137899) = [(25484, 2), (25485, 2), (25486, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum067 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum068 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum069 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum067 (mem127 Elkies28.K28Q020.datum067 hm0) ⟨25484, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum068 (mem127 Elkies28.K28Q020.datum068 hm1) ⟨25485, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum069 (mem127 Elkies28.K28Q020.datum069 hm2) ⟨25486, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137899

namespace Row137900
local instance : Fact (Nat.Prime 293147) := ⟨Elkies28.K28Q020.datum070.prime⟩
noncomputable def split : SplitData 293147 where
  t0 := Elkies28.K28Q020.datum070.translatedRoot
  t1 := Elkies28.K28Q020.datum071.translatedRoot
  t2 := Elkies28.K28Q020.datum072.translatedRoot
  exponent := Elkies28.K28Q020.datum070.exponent
  root0 := Elkies28.K28Q020.datum070.root
  root1 := Elkies28.K28Q020.datum071.root
  root2 := Elkies28.K28Q020.datum072.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25487, by decide⟩ ⟨25488, by decide⟩ ⟨25489, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137900) = [(25487, 2), (25488, 2), (25489, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum070 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum071 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum072 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum070 (mem127 Elkies28.K28Q020.datum070 hm0) ⟨25487, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum071 (mem127 Elkies28.K28Q020.datum071 hm1) ⟨25488, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum072 (mem127 Elkies28.K28Q020.datum072 hm2) ⟨25489, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137900

namespace Row137901
local instance : Fact (Nat.Prime 293263) := ⟨Elkies28.K28Q020.datum082.prime⟩
noncomputable def split : SplitData 293263 where
  t0 := Elkies28.K28Q020.datum082.translatedRoot
  t1 := Elkies28.K28Q020.datum083.translatedRoot
  t2 := Elkies28.K28Q020.datum084.translatedRoot
  exponent := Elkies28.K28Q020.datum082.exponent
  root0 := Elkies28.K28Q020.datum082.root
  root1 := Elkies28.K28Q020.datum083.root
  root2 := Elkies28.K28Q020.datum084.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25499, by decide⟩ ⟨25500, by decide⟩ ⟨25501, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137901) = [(25499, 2), (25500, 2), (25501, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum082 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum083 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum084 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum082 (mem127 Elkies28.K28Q020.datum082 hm0) ⟨25499, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum083 (mem127 Elkies28.K28Q020.datum083 hm1) ⟨25500, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum084 (mem127 Elkies28.K28Q020.datum084 hm2) ⟨25501, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137901

namespace Row137902
local instance : Fact (Nat.Prime 293357) := ⟨Elkies28.K28Q020.datum090.prime⟩
noncomputable def split : SplitData 293357 where
  t0 := Elkies28.K28Q020.datum090.translatedRoot
  t1 := Elkies28.K28Q020.datum091.translatedRoot
  t2 := Elkies28.K28Q020.datum092.translatedRoot
  exponent := Elkies28.K28Q020.datum090.exponent
  root0 := Elkies28.K28Q020.datum090.root
  root1 := Elkies28.K28Q020.datum091.root
  root2 := Elkies28.K28Q020.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25507, by decide⟩ ⟨25508, by decide⟩ ⟨25509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137902) = [(25507, 2), (25508, 2), (25509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum090 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum091 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum092 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum090 (mem127 Elkies28.K28Q020.datum090 hm0) ⟨25507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum091 (mem127 Elkies28.K28Q020.datum091 hm1) ⟨25508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum092 (mem127 Elkies28.K28Q020.datum092 hm2) ⟨25509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137902

namespace Row137903
local instance : Fact (Nat.Prime 293441) := ⟨Elkies28.K28Q020.datum096.prime⟩
noncomputable def split : SplitData 293441 where
  t0 := Elkies28.K28Q020.datum096.translatedRoot
  t1 := Elkies28.K28Q020.datum097.translatedRoot
  t2 := Elkies28.K28Q020.datum098.translatedRoot
  exponent := Elkies28.K28Q020.datum096.exponent
  root0 := Elkies28.K28Q020.datum096.root
  root1 := Elkies28.K28Q020.datum097.root
  root2 := Elkies28.K28Q020.datum098.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25513, by decide⟩ ⟨25514, by decide⟩ ⟨25515, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137903) = [(25513, 2), (25514, 2), (25515, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum096 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum097 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum098 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum096 (mem127 Elkies28.K28Q020.datum096 hm0) ⟨25513, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum097 (mem127 Elkies28.K28Q020.datum097 hm1) ⟨25514, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum098 (mem127 Elkies28.K28Q020.datum098 hm2) ⟨25515, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137903

namespace Row137904
local instance : Fact (Nat.Prime 293677) := ⟨Elkies28.K28Q020.datum102.prime⟩
noncomputable def split : SplitData 293677 where
  t0 := Elkies28.K28Q020.datum102.translatedRoot
  t1 := Elkies28.K28Q020.datum103.translatedRoot
  t2 := Elkies28.K28Q020.datum104.translatedRoot
  exponent := Elkies28.K28Q020.datum102.exponent
  root0 := Elkies28.K28Q020.datum102.root
  root1 := Elkies28.K28Q020.datum103.root
  root2 := Elkies28.K28Q020.datum104.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25519, by decide⟩ ⟨25520, by decide⟩ ⟨25521, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137904) = [(25519, 2), (25520, 2), (25521, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum102 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum103 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum104 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum102 (mem127 Elkies28.K28Q020.datum102 hm0) ⟨25519, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum103 (mem127 Elkies28.K28Q020.datum103 hm1) ⟨25520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum104 (mem127 Elkies28.K28Q020.datum104 hm2) ⟨25521, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137904

namespace Row137905
local instance : Fact (Nat.Prime 293681) := ⟨Elkies28.K28Q020.datum105.prime⟩
noncomputable def split : SplitData 293681 where
  t0 := Elkies28.K28Q020.datum105.translatedRoot
  t1 := Elkies28.K28Q020.datum106.translatedRoot
  t2 := Elkies28.K28Q020.datum107.translatedRoot
  exponent := Elkies28.K28Q020.datum105.exponent
  root0 := Elkies28.K28Q020.datum105.root
  root1 := Elkies28.K28Q020.datum106.root
  root2 := Elkies28.K28Q020.datum107.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25522, by decide⟩ ⟨25523, by decide⟩ ⟨25524, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137905) = [(25522, 2), (25523, 2), (25524, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum105 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum106 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum107 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum105 (mem127 Elkies28.K28Q020.datum105 hm0) ⟨25522, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum106 (mem127 Elkies28.K28Q020.datum106 hm1) ⟨25523, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum107 (mem127 Elkies28.K28Q020.datum107 hm2) ⟨25524, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137905

namespace Row137906
local instance : Fact (Nat.Prime 293717) := ⟨Elkies28.K28Q020.datum109.prime⟩
noncomputable def split : SplitData 293717 where
  t0 := Elkies28.K28Q020.datum109.translatedRoot
  t1 := Elkies28.K28Q020.datum110.translatedRoot
  t2 := Elkies28.K28Q020.datum111.translatedRoot
  exponent := Elkies28.K28Q020.datum109.exponent
  root0 := Elkies28.K28Q020.datum109.root
  root1 := Elkies28.K28Q020.datum110.root
  root2 := Elkies28.K28Q020.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25526, by decide⟩ ⟨25527, by decide⟩ ⟨25528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137906) = [(25526, 2), (25527, 2), (25528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum109 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum110 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum111 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum109 (mem127 Elkies28.K28Q020.datum109 hm0) ⟨25526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum110 (mem127 Elkies28.K28Q020.datum110 hm1) ⟨25527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum111 (mem127 Elkies28.K28Q020.datum111 hm2) ⟨25528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137906

namespace Row137907
local instance : Fact (Nat.Prime 293863) := ⟨Elkies28.K28Q020.datum118.prime⟩
noncomputable def split : SplitData 293863 where
  t0 := Elkies28.K28Q020.datum118.translatedRoot
  t1 := Elkies28.K28Q020.datum119.translatedRoot
  t2 := Elkies28.K28Q020.datum120.translatedRoot
  exponent := Elkies28.K28Q020.datum118.exponent
  root0 := Elkies28.K28Q020.datum118.root
  root1 := Elkies28.K28Q020.datum119.root
  root2 := Elkies28.K28Q020.datum120.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25535, by decide⟩ ⟨25536, by decide⟩ ⟨25537, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137907) = [(25535, 2), (25536, 2), (25537, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum118 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum119 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum120 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum118 (mem127 Elkies28.K28Q020.datum118 hm0) ⟨25535, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum119 (mem127 Elkies28.K28Q020.datum119 hm1) ⟨25536, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum120 (mem127 Elkies28.K28Q020.datum120 hm2) ⟨25537, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137907

namespace Row137908
local instance : Fact (Nat.Prime 294103) := ⟨Elkies28.K28Q020.datum130.prime⟩
noncomputable def split : SplitData 294103 where
  t0 := Elkies28.K28Q020.datum130.translatedRoot
  t1 := Elkies28.K28Q020.datum131.translatedRoot
  t2 := Elkies28.K28Q020.datum132.translatedRoot
  exponent := Elkies28.K28Q020.datum130.exponent
  root0 := Elkies28.K28Q020.datum130.root
  root1 := Elkies28.K28Q020.datum131.root
  root2 := Elkies28.K28Q020.datum132.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25547, by decide⟩ ⟨25548, by decide⟩ ⟨25549, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137908) = [(25547, 2), (25548, 2), (25549, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum130 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum131 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum132 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum130 (mem127 Elkies28.K28Q020.datum130 hm0) ⟨25547, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum131 (mem127 Elkies28.K28Q020.datum131 hm1) ⟨25548, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum132 (mem127 Elkies28.K28Q020.datum132 hm2) ⟨25549, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137908

namespace Row137909
local instance : Fact (Nat.Prime 294211) := ⟨Elkies28.K28Q020.datum134.prime⟩
noncomputable def split : SplitData 294211 where
  t0 := Elkies28.K28Q020.datum134.translatedRoot
  t1 := Elkies28.K28Q020.datum135.translatedRoot
  t2 := Elkies28.K28Q020.datum136.translatedRoot
  exponent := Elkies28.K28Q020.datum134.exponent
  root0 := Elkies28.K28Q020.datum134.root
  root1 := Elkies28.K28Q020.datum135.root
  root2 := Elkies28.K28Q020.datum136.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25551, by decide⟩ ⟨25552, by decide⟩ ⟨25553, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137909) = [(25551, 2), (25552, 2), (25553, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum134 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum135 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum136 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum134 (mem127 Elkies28.K28Q020.datum134 hm0) ⟨25551, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum135 (mem127 Elkies28.K28Q020.datum135 hm1) ⟨25552, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum136 (mem127 Elkies28.K28Q020.datum136 hm2) ⟨25553, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137909

namespace Row137910
local instance : Fact (Nat.Prime 294319) := ⟨Elkies28.K28Q020.datum143.prime⟩
noncomputable def split : SplitData 294319 where
  t0 := Elkies28.K28Q020.datum143.translatedRoot
  t1 := Elkies28.K28Q020.datum144.translatedRoot
  t2 := Elkies28.K28Q020.datum145.translatedRoot
  exponent := Elkies28.K28Q020.datum143.exponent
  root0 := Elkies28.K28Q020.datum143.root
  root1 := Elkies28.K28Q020.datum144.root
  root2 := Elkies28.K28Q020.datum145.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25560, by decide⟩ ⟨25561, by decide⟩ ⟨25562, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137910) = [(25560, 2), (25561, 2), (25562, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum143 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum144 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum145 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum143 (mem127 Elkies28.K28Q020.datum143 hm0) ⟨25560, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum144 (mem127 Elkies28.K28Q020.datum144 hm1) ⟨25561, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum145 (mem127 Elkies28.K28Q020.datum145 hm2) ⟨25562, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137910

namespace Row137911
local instance : Fact (Nat.Prime 294383) := ⟨Elkies28.K28Q020.datum150.prime⟩
noncomputable def split : SplitData 294383 where
  t0 := Elkies28.K28Q020.datum150.translatedRoot
  t1 := Elkies28.K28Q020.datum151.translatedRoot
  t2 := Elkies28.K28Q020.datum152.translatedRoot
  exponent := Elkies28.K28Q020.datum150.exponent
  root0 := Elkies28.K28Q020.datum150.root
  root1 := Elkies28.K28Q020.datum151.root
  root2 := Elkies28.K28Q020.datum152.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25567, by decide⟩ ⟨25568, by decide⟩ ⟨25569, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137911) = [(25567, 2), (25568, 2), (25569, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum150 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum151 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum152 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum150 (mem127 Elkies28.K28Q020.datum150 hm0) ⟨25567, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum151 (mem127 Elkies28.K28Q020.datum151 hm1) ⟨25568, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum152 (mem127 Elkies28.K28Q020.datum152 hm2) ⟨25569, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137911

namespace Row137912
local instance : Fact (Nat.Prime 294509) := ⟨Elkies28.K28Q020.datum156.prime⟩
noncomputable def split : SplitData 294509 where
  t0 := Elkies28.K28Q020.datum156.translatedRoot
  t1 := Elkies28.K28Q020.datum157.translatedRoot
  t2 := Elkies28.K28Q020.datum158.translatedRoot
  exponent := Elkies28.K28Q020.datum156.exponent
  root0 := Elkies28.K28Q020.datum156.root
  root1 := Elkies28.K28Q020.datum157.root
  root2 := Elkies28.K28Q020.datum158.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25573, by decide⟩ ⟨25574, by decide⟩ ⟨25575, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137912) = [(25573, 2), (25574, 2), (25575, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum156 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum157 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum158 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum156 (mem127 Elkies28.K28Q020.datum156 hm0) ⟨25573, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum157 (mem127 Elkies28.K28Q020.datum157 hm1) ⟨25574, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum158 (mem127 Elkies28.K28Q020.datum158 hm2) ⟨25575, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137912

namespace Row137913
local instance : Fact (Nat.Prime 294529) := ⟨Elkies28.K28Q020.datum160.prime⟩
noncomputable def split : SplitData 294529 where
  t0 := Elkies28.K28Q020.datum160.translatedRoot
  t1 := Elkies28.K28Q020.datum161.translatedRoot
  t2 := Elkies28.K28Q020.datum162.translatedRoot
  exponent := Elkies28.K28Q020.datum160.exponent
  root0 := Elkies28.K28Q020.datum160.root
  root1 := Elkies28.K28Q020.datum161.root
  root2 := Elkies28.K28Q020.datum162.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25577, by decide⟩ ⟨25578, by decide⟩ ⟨25579, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137913) = [(25577, 2), (25578, 2), (25579, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum160 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum161 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum162 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum160 (mem127 Elkies28.K28Q020.datum160 hm0) ⟨25577, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum161 (mem127 Elkies28.K28Q020.datum161 hm1) ⟨25578, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum162 (mem127 Elkies28.K28Q020.datum162 hm2) ⟨25579, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137913

namespace Row137914
local instance : Fact (Nat.Prime 294761) := ⟨Elkies28.K28Q020.datum169.prime⟩
noncomputable def split : SplitData 294761 where
  t0 := Elkies28.K28Q020.datum169.translatedRoot
  t1 := Elkies28.K28Q020.datum170.translatedRoot
  t2 := Elkies28.K28Q020.datum171.translatedRoot
  exponent := Elkies28.K28Q020.datum169.exponent
  root0 := Elkies28.K28Q020.datum169.root
  root1 := Elkies28.K28Q020.datum170.root
  root2 := Elkies28.K28Q020.datum171.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25586, by decide⟩ ⟨25587, by decide⟩ ⟨25588, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137914) = [(25586, 2), (25587, 2), (25588, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum169 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum170 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum171 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum169 (mem127 Elkies28.K28Q020.datum169 hm0) ⟨25586, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum170 (mem127 Elkies28.K28Q020.datum170 hm1) ⟨25587, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum171 (mem127 Elkies28.K28Q020.datum171 hm2) ⟨25588, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137914

namespace Row137915
local instance : Fact (Nat.Prime 294821) := ⟨Elkies28.K28Q020.datum177.prime⟩
noncomputable def split : SplitData 294821 where
  t0 := Elkies28.K28Q020.datum177.translatedRoot
  t1 := Elkies28.K28Q020.datum178.translatedRoot
  t2 := Elkies28.K28Q020.datum179.translatedRoot
  exponent := Elkies28.K28Q020.datum177.exponent
  root0 := Elkies28.K28Q020.datum177.root
  root1 := Elkies28.K28Q020.datum178.root
  root2 := Elkies28.K28Q020.datum179.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25594, by decide⟩ ⟨25595, by decide⟩ ⟨25596, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137915) = [(25594, 2), (25595, 2), (25596, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum177 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum178 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum179 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum177 (mem127 Elkies28.K28Q020.datum177 hm0) ⟨25594, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum178 (mem127 Elkies28.K28Q020.datum178 hm1) ⟨25595, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum179 (mem127 Elkies28.K28Q020.datum179 hm2) ⟨25596, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137915

namespace Row137916
local instance : Fact (Nat.Prime 294887) := ⟨Elkies28.K28Q020.datum181.prime⟩
noncomputable def split : SplitData 294887 where
  t0 := Elkies28.K28Q020.datum181.translatedRoot
  t1 := Elkies28.K28Q020.datum182.translatedRoot
  t2 := Elkies28.K28Q020.datum183.translatedRoot
  exponent := Elkies28.K28Q020.datum181.exponent
  root0 := Elkies28.K28Q020.datum181.root
  root1 := Elkies28.K28Q020.datum182.root
  root2 := Elkies28.K28Q020.datum183.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25598, by decide⟩ ⟨25599, by decide⟩ ⟨25600, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137916) = [(25598, 2), (25599, 2), (25600, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum181 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum182 ∈ Elkies28.K28C127.rawData := by simp [Elkies28.K28C127.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum183 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum181 (mem127 Elkies28.K28Q020.datum181 hm0) ⟨25598, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum182 (mem127 Elkies28.K28Q020.datum182 hm1) ⟨25599, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum183 (mem128 Elkies28.K28Q020.datum183 hm2) ⟨25600, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137916

namespace Row137917
local instance : Fact (Nat.Prime 294893) := ⟨Elkies28.K28Q020.datum184.prime⟩
noncomputable def split : SplitData 294893 where
  t0 := Elkies28.K28Q020.datum184.translatedRoot
  t1 := Elkies28.K28Q020.datum185.translatedRoot
  t2 := Elkies28.K28Q020.datum186.translatedRoot
  exponent := Elkies28.K28Q020.datum184.exponent
  root0 := Elkies28.K28Q020.datum184.root
  root1 := Elkies28.K28Q020.datum185.root
  root2 := Elkies28.K28Q020.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25601, by decide⟩ ⟨25602, by decide⟩ ⟨25603, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137917) = [(25601, 2), (25602, 2), (25603, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum184 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum185 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum186 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum184 (mem128 Elkies28.K28Q020.datum184 hm0) ⟨25601, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum185 (mem128 Elkies28.K28Q020.datum185 hm1) ⟨25602, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum186 (mem128 Elkies28.K28Q020.datum186 hm2) ⟨25603, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137917

namespace Row137918
local instance : Fact (Nat.Prime 294949) := ⟨Elkies28.K28Q020.datum190.prime⟩
noncomputable def split : SplitData 294949 where
  t0 := Elkies28.K28Q020.datum190.translatedRoot
  t1 := Elkies28.K28Q020.datum191.translatedRoot
  t2 := Elkies28.K28Q020.datum192.translatedRoot
  exponent := Elkies28.K28Q020.datum190.exponent
  root0 := Elkies28.K28Q020.datum190.root
  root1 := Elkies28.K28Q020.datum191.root
  root2 := Elkies28.K28Q020.datum192.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25607, by decide⟩ ⟨25608, by decide⟩ ⟨25609, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137918) = [(25607, 2), (25608, 2), (25609, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum190 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum191 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum192 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum190 (mem128 Elkies28.K28Q020.datum190 hm0) ⟨25607, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum191 (mem128 Elkies28.K28Q020.datum191 hm1) ⟨25608, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum192 (mem128 Elkies28.K28Q020.datum192 hm2) ⟨25609, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137918

namespace Row137919
local instance : Fact (Nat.Prime 294953) := ⟨Elkies28.K28Q020.datum193.prime⟩
noncomputable def split : SplitData 294953 where
  t0 := Elkies28.K28Q020.datum193.translatedRoot
  t1 := Elkies28.K28Q020.datum194.translatedRoot
  t2 := Elkies28.K28Q020.datum195.translatedRoot
  exponent := Elkies28.K28Q020.datum193.exponent
  root0 := Elkies28.K28Q020.datum193.root
  root1 := Elkies28.K28Q020.datum194.root
  root2 := Elkies28.K28Q020.datum195.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25610, by decide⟩ ⟨25611, by decide⟩ ⟨25612, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137919) = [(25610, 2), (25611, 2), (25612, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum193 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum194 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum195 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum193 (mem128 Elkies28.K28Q020.datum193 hm0) ⟨25610, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum194 (mem128 Elkies28.K28Q020.datum194 hm1) ⟨25611, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum195 (mem128 Elkies28.K28Q020.datum195 hm2) ⟨25612, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137919

namespace Row137920
local instance : Fact (Nat.Prime 294979) := ⟨Elkies28.K28Q020.datum196.prime⟩
noncomputable def split : SplitData 294979 where
  t0 := Elkies28.K28Q020.datum196.translatedRoot
  t1 := Elkies28.K28Q020.datum197.translatedRoot
  t2 := Elkies28.K28Q020.datum198.translatedRoot
  exponent := Elkies28.K28Q020.datum196.exponent
  root0 := Elkies28.K28Q020.datum196.root
  root1 := Elkies28.K28Q020.datum197.root
  root2 := Elkies28.K28Q020.datum198.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25613, by decide⟩ ⟨25614, by decide⟩ ⟨25615, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137920) = [(25613, 2), (25614, 2), (25615, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum196 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum197 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum198 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum196 (mem128 Elkies28.K28Q020.datum196 hm0) ⟨25613, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum197 (mem128 Elkies28.K28Q020.datum197 hm1) ⟨25614, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum198 (mem128 Elkies28.K28Q020.datum198 hm2) ⟨25615, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137920

namespace Row137921
local instance : Fact (Nat.Prime 294989) := ⟨Elkies28.K28Q020.datum199.prime⟩
noncomputable def split : SplitData 294989 where
  t0 := Elkies28.K28Q020.datum199.translatedRoot
  t1 := Elkies28.K28Q020.datum200.translatedRoot
  t2 := Elkies28.K28Q020.datum201.translatedRoot
  exponent := Elkies28.K28Q020.datum199.exponent
  root0 := Elkies28.K28Q020.datum199.root
  root1 := Elkies28.K28Q020.datum200.root
  root2 := Elkies28.K28Q020.datum201.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25616, by decide⟩ ⟨25617, by decide⟩ ⟨25618, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137921) = [(25616, 2), (25617, 2), (25618, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum199 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum200 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum201 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum199 (mem128 Elkies28.K28Q020.datum199 hm0) ⟨25616, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum200 (mem128 Elkies28.K28Q020.datum200 hm1) ⟨25617, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum201 (mem128 Elkies28.K28Q020.datum201 hm2) ⟨25618, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137921

namespace Row137922
local instance : Fact (Nat.Prime 295039) := ⟨Elkies28.K28Q020.datum205.prime⟩
noncomputable def split : SplitData 295039 where
  t0 := Elkies28.K28Q020.datum205.translatedRoot
  t1 := Elkies28.K28Q020.datum206.translatedRoot
  t2 := Elkies28.K28Q020.datum207.translatedRoot
  exponent := Elkies28.K28Q020.datum205.exponent
  root0 := Elkies28.K28Q020.datum205.root
  root1 := Elkies28.K28Q020.datum206.root
  root2 := Elkies28.K28Q020.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25622, by decide⟩ ⟨25623, by decide⟩ ⟨25624, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137922) = [(25622, 2), (25623, 2), (25624, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum205 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum206 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum207 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum205 (mem128 Elkies28.K28Q020.datum205 hm0) ⟨25622, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum206 (mem128 Elkies28.K28Q020.datum206 hm1) ⟨25623, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum207 (mem128 Elkies28.K28Q020.datum207 hm2) ⟨25624, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137922

namespace Row137923
local instance : Fact (Nat.Prime 295081) := ⟨Elkies28.K28Q020.datum210.prime⟩
noncomputable def split : SplitData 295081 where
  t0 := Elkies28.K28Q020.datum210.translatedRoot
  t1 := Elkies28.K28Q020.datum211.translatedRoot
  t2 := Elkies28.K28Q020.datum212.translatedRoot
  exponent := Elkies28.K28Q020.datum210.exponent
  root0 := Elkies28.K28Q020.datum210.root
  root1 := Elkies28.K28Q020.datum211.root
  root2 := Elkies28.K28Q020.datum212.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25627, by decide⟩ ⟨25628, by decide⟩ ⟨25629, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137923) = [(25627, 2), (25628, 2), (25629, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum210 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum211 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum212 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum210 (mem128 Elkies28.K28Q020.datum210 hm0) ⟨25627, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum211 (mem128 Elkies28.K28Q020.datum211 hm1) ⟨25628, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum212 (mem128 Elkies28.K28Q020.datum212 hm2) ⟨25629, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137923

namespace Row137924
local instance : Fact (Nat.Prime 295123) := ⟨Elkies28.K28Q020.datum213.prime⟩
noncomputable def split : SplitData 295123 where
  t0 := Elkies28.K28Q020.datum213.translatedRoot
  t1 := Elkies28.K28Q020.datum214.translatedRoot
  t2 := Elkies28.K28Q020.datum215.translatedRoot
  exponent := Elkies28.K28Q020.datum213.exponent
  root0 := Elkies28.K28Q020.datum213.root
  root1 := Elkies28.K28Q020.datum214.root
  root2 := Elkies28.K28Q020.datum215.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25630, by decide⟩ ⟨25631, by decide⟩ ⟨25632, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137924) = [(25630, 2), (25631, 2), (25632, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum213 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum214 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum215 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum213 (mem128 Elkies28.K28Q020.datum213 hm0) ⟨25630, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum214 (mem128 Elkies28.K28Q020.datum214 hm1) ⟨25631, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum215 (mem128 Elkies28.K28Q020.datum215 hm2) ⟨25632, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137924

namespace Row137925
local instance : Fact (Nat.Prime 295219) := ⟨Elkies28.K28Q020.datum219.prime⟩
noncomputable def split : SplitData 295219 where
  t0 := Elkies28.K28Q020.datum219.translatedRoot
  t1 := Elkies28.K28Q020.datum220.translatedRoot
  t2 := Elkies28.K28Q020.datum221.translatedRoot
  exponent := Elkies28.K28Q020.datum219.exponent
  root0 := Elkies28.K28Q020.datum219.root
  root1 := Elkies28.K28Q020.datum220.root
  root2 := Elkies28.K28Q020.datum221.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25636, by decide⟩ ⟨25637, by decide⟩ ⟨25638, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137925) = [(25636, 2), (25637, 2), (25638, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum219 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum220 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum221 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum219 (mem128 Elkies28.K28Q020.datum219 hm0) ⟨25636, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum220 (mem128 Elkies28.K28Q020.datum220 hm1) ⟨25637, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum221 (mem128 Elkies28.K28Q020.datum221 hm2) ⟨25638, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137925

namespace Row137926
local instance : Fact (Nat.Prime 295247) := ⟨Elkies28.K28Q020.datum222.prime⟩
noncomputable def split : SplitData 295247 where
  t0 := Elkies28.K28Q020.datum222.translatedRoot
  t1 := Elkies28.K28Q020.datum223.translatedRoot
  t2 := Elkies28.K28Q020.datum224.translatedRoot
  exponent := Elkies28.K28Q020.datum222.exponent
  root0 := Elkies28.K28Q020.datum222.root
  root1 := Elkies28.K28Q020.datum223.root
  root2 := Elkies28.K28Q020.datum224.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25639, by decide⟩ ⟨25640, by decide⟩ ⟨25641, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137926) = [(25639, 2), (25640, 2), (25641, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum222 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum223 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum224 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum222 (mem128 Elkies28.K28Q020.datum222 hm0) ⟨25639, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum223 (mem128 Elkies28.K28Q020.datum223 hm1) ⟨25640, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum224 (mem128 Elkies28.K28Q020.datum224 hm2) ⟨25641, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137926

namespace Row137927
local instance : Fact (Nat.Prime 295319) := ⟨Elkies28.K28Q020.datum228.prime⟩
noncomputable def split : SplitData 295319 where
  t0 := Elkies28.K28Q020.datum228.translatedRoot
  t1 := Elkies28.K28Q020.datum229.translatedRoot
  t2 := Elkies28.K28Q020.datum230.translatedRoot
  exponent := Elkies28.K28Q020.datum228.exponent
  root0 := Elkies28.K28Q020.datum228.root
  root1 := Elkies28.K28Q020.datum229.root
  root2 := Elkies28.K28Q020.datum230.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25645, by decide⟩ ⟨25646, by decide⟩ ⟨25647, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137927) = [(25645, 2), (25646, 2), (25647, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum228 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum229 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum230 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum228 (mem128 Elkies28.K28Q020.datum228 hm0) ⟨25645, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum229 (mem128 Elkies28.K28Q020.datum229 hm1) ⟨25646, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum230 (mem128 Elkies28.K28Q020.datum230 hm2) ⟨25647, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137927

namespace Row137928
local instance : Fact (Nat.Prime 295357) := ⟨Elkies28.K28Q020.datum232.prime⟩
noncomputable def split : SplitData 295357 where
  t0 := Elkies28.K28Q020.datum232.translatedRoot
  t1 := Elkies28.K28Q020.datum233.translatedRoot
  t2 := Elkies28.K28Q020.datum234.translatedRoot
  exponent := Elkies28.K28Q020.datum232.exponent
  root0 := Elkies28.K28Q020.datum232.root
  root1 := Elkies28.K28Q020.datum233.root
  root2 := Elkies28.K28Q020.datum234.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25649, by decide⟩ ⟨25650, by decide⟩ ⟨25651, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137928) = [(25649, 2), (25650, 2), (25651, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum232 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum233 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum234 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum232 (mem128 Elkies28.K28Q020.datum232 hm0) ⟨25649, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum233 (mem128 Elkies28.K28Q020.datum233 hm1) ⟨25650, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum234 (mem128 Elkies28.K28Q020.datum234 hm2) ⟨25651, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137928

namespace Row137929
local instance : Fact (Nat.Prime 295433) := ⟨Elkies28.K28Q020.datum238.prime⟩
noncomputable def split : SplitData 295433 where
  t0 := Elkies28.K28Q020.datum238.translatedRoot
  t1 := Elkies28.K28Q020.datum239.translatedRoot
  t2 := Elkies28.K28Q020.datum240.translatedRoot
  exponent := Elkies28.K28Q020.datum238.exponent
  root0 := Elkies28.K28Q020.datum238.root
  root1 := Elkies28.K28Q020.datum239.root
  root2 := Elkies28.K28Q020.datum240.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25655, by decide⟩ ⟨25656, by decide⟩ ⟨25657, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137929) = [(25655, 2), (25656, 2), (25657, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum238 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum239 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum240 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum238 (mem128 Elkies28.K28Q020.datum238 hm0) ⟨25655, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum239 (mem128 Elkies28.K28Q020.datum239 hm1) ⟨25656, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum240 (mem128 Elkies28.K28Q020.datum240 hm2) ⟨25657, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137929

namespace Row137930
local instance : Fact (Nat.Prime 295541) := ⟨Elkies28.K28Q020.datum243.prime⟩
noncomputable def split : SplitData 295541 where
  t0 := Elkies28.K28Q020.datum243.translatedRoot
  t1 := Elkies28.K28Q020.datum244.translatedRoot
  t2 := Elkies28.K28Q020.datum245.translatedRoot
  exponent := Elkies28.K28Q020.datum243.exponent
  root0 := Elkies28.K28Q020.datum243.root
  root1 := Elkies28.K28Q020.datum244.root
  root2 := Elkies28.K28Q020.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25660, by decide⟩ ⟨25661, by decide⟩ ⟨25662, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137930) = [(25660, 2), (25661, 2), (25662, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum243 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum244 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum245 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum243 (mem128 Elkies28.K28Q020.datum243 hm0) ⟨25660, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum244 (mem128 Elkies28.K28Q020.datum244 hm1) ⟨25661, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum245 (mem128 Elkies28.K28Q020.datum245 hm2) ⟨25662, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137930

namespace Row137931
local instance : Fact (Nat.Prime 295663) := ⟨Elkies28.K28Q020.datum247.prime⟩
noncomputable def split : SplitData 295663 where
  t0 := Elkies28.K28Q020.datum247.translatedRoot
  t1 := Elkies28.K28Q020.datum248.translatedRoot
  t2 := Elkies28.K28Q020.datum249.translatedRoot
  exponent := Elkies28.K28Q020.datum247.exponent
  root0 := Elkies28.K28Q020.datum247.root
  root1 := Elkies28.K28Q020.datum248.root
  root2 := Elkies28.K28Q020.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25664, by decide⟩ ⟨25665, by decide⟩ ⟨25666, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137931) = [(25664, 2), (25665, 2), (25666, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum247 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum248 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum249 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum247 (mem128 Elkies28.K28Q020.datum247 hm0) ⟨25664, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum248 (mem128 Elkies28.K28Q020.datum248 hm1) ⟨25665, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum249 (mem128 Elkies28.K28Q020.datum249 hm2) ⟨25666, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137931

namespace Row137932
local instance : Fact (Nat.Prime 295777) := ⟨Elkies28.K28Q020.datum256.prime⟩
noncomputable def split : SplitData 295777 where
  t0 := Elkies28.K28Q020.datum256.translatedRoot
  t1 := Elkies28.K28Q020.datum257.translatedRoot
  t2 := Elkies28.K28Q020.datum258.translatedRoot
  exponent := Elkies28.K28Q020.datum256.exponent
  root0 := Elkies28.K28Q020.datum256.root
  root1 := Elkies28.K28Q020.datum257.root
  root2 := Elkies28.K28Q020.datum258.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25673, by decide⟩ ⟨25674, by decide⟩ ⟨25675, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137932) = [(25673, 2), (25674, 2), (25675, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum256 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum257 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum258 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum256 (mem128 Elkies28.K28Q020.datum256 hm0) ⟨25673, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum257 (mem128 Elkies28.K28Q020.datum257 hm1) ⟨25674, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum258 (mem128 Elkies28.K28Q020.datum258 hm2) ⟨25675, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137932

namespace Row137933
local instance : Fact (Nat.Prime 295819) := ⟨Elkies28.K28Q020.datum260.prime⟩
noncomputable def split : SplitData 295819 where
  t0 := Elkies28.K28Q020.datum260.translatedRoot
  t1 := Elkies28.K28Q020.datum261.translatedRoot
  t2 := Elkies28.K28Q020.datum262.translatedRoot
  exponent := Elkies28.K28Q020.datum260.exponent
  root0 := Elkies28.K28Q020.datum260.root
  root1 := Elkies28.K28Q020.datum261.root
  root2 := Elkies28.K28Q020.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25677, by decide⟩ ⟨25678, by decide⟩ ⟨25679, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137933) = [(25677, 2), (25678, 2), (25679, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum260 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum261 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum262 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum260 (mem128 Elkies28.K28Q020.datum260 hm0) ⟨25677, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum261 (mem128 Elkies28.K28Q020.datum261 hm1) ⟨25678, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum262 (mem128 Elkies28.K28Q020.datum262 hm2) ⟨25679, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137933

namespace Row137934
local instance : Fact (Nat.Prime 295837) := ⟨Elkies28.K28Q020.datum263.prime⟩
noncomputable def split : SplitData 295837 where
  t0 := Elkies28.K28Q020.datum263.translatedRoot
  t1 := Elkies28.K28Q020.datum264.translatedRoot
  t2 := Elkies28.K28Q020.datum265.translatedRoot
  exponent := Elkies28.K28Q020.datum263.exponent
  root0 := Elkies28.K28Q020.datum263.root
  root1 := Elkies28.K28Q020.datum264.root
  root2 := Elkies28.K28Q020.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25680, by decide⟩ ⟨25681, by decide⟩ ⟨25682, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137934) = [(25680, 2), (25681, 2), (25682, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum263 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum264 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum265 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum263 (mem128 Elkies28.K28Q020.datum263 hm0) ⟨25680, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum264 (mem128 Elkies28.K28Q020.datum264 hm1) ⟨25681, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum265 (mem128 Elkies28.K28Q020.datum265 hm2) ⟨25682, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137934

namespace Row137935
local instance : Fact (Nat.Prime 295901) := ⟨Elkies28.K28Q020.datum269.prime⟩
noncomputable def split : SplitData 295901 where
  t0 := Elkies28.K28Q020.datum269.translatedRoot
  t1 := Elkies28.K28Q020.datum270.translatedRoot
  t2 := Elkies28.K28Q020.datum271.translatedRoot
  exponent := Elkies28.K28Q020.datum269.exponent
  root0 := Elkies28.K28Q020.datum269.root
  root1 := Elkies28.K28Q020.datum270.root
  root2 := Elkies28.K28Q020.datum271.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25686, by decide⟩ ⟨25687, by decide⟩ ⟨25688, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137935) = [(25686, 2), (25687, 2), (25688, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum269 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum270 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum271 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum269 (mem128 Elkies28.K28Q020.datum269 hm0) ⟨25686, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum270 (mem128 Elkies28.K28Q020.datum270 hm1) ⟨25687, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum271 (mem128 Elkies28.K28Q020.datum271 hm2) ⟨25688, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137935

namespace Row137936
local instance : Fact (Nat.Prime 295961) := ⟨Elkies28.K28Q020.datum276.prime⟩
noncomputable def split : SplitData 295961 where
  t0 := Elkies28.K28Q020.datum276.translatedRoot
  t1 := Elkies28.K28Q020.datum277.translatedRoot
  t2 := Elkies28.K28Q020.datum278.translatedRoot
  exponent := Elkies28.K28Q020.datum276.exponent
  root0 := Elkies28.K28Q020.datum276.root
  root1 := Elkies28.K28Q020.datum277.root
  root2 := Elkies28.K28Q020.datum278.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25693, by decide⟩ ⟨25694, by decide⟩ ⟨25695, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137936) = [(25693, 2), (25694, 2), (25695, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum276 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum277 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum278 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum276 (mem128 Elkies28.K28Q020.datum276 hm0) ⟨25693, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum277 (mem128 Elkies28.K28Q020.datum277 hm1) ⟨25694, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum278 (mem128 Elkies28.K28Q020.datum278 hm2) ⟨25695, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137936

namespace Row137937
local instance : Fact (Nat.Prime 296027) := ⟨Elkies28.K28Q020.datum280.prime⟩
noncomputable def split : SplitData 296027 where
  t0 := Elkies28.K28Q020.datum280.translatedRoot
  t1 := Elkies28.K28Q020.datum281.translatedRoot
  t2 := Elkies28.K28Q020.datum282.translatedRoot
  exponent := Elkies28.K28Q020.datum280.exponent
  root0 := Elkies28.K28Q020.datum280.root
  root1 := Elkies28.K28Q020.datum281.root
  root2 := Elkies28.K28Q020.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25697, by decide⟩ ⟨25698, by decide⟩ ⟨25699, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137937) = [(25697, 2), (25698, 2), (25699, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum280 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum281 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum282 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum280 (mem128 Elkies28.K28Q020.datum280 hm0) ⟨25697, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum281 (mem128 Elkies28.K28Q020.datum281 hm1) ⟨25698, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum282 (mem128 Elkies28.K28Q020.datum282 hm2) ⟨25699, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137937

namespace Row137938
local instance : Fact (Nat.Prime 296041) := ⟨Elkies28.K28Q020.datum283.prime⟩
noncomputable def split : SplitData 296041 where
  t0 := Elkies28.K28Q020.datum283.translatedRoot
  t1 := Elkies28.K28Q020.datum284.translatedRoot
  t2 := Elkies28.K28Q020.datum285.translatedRoot
  exponent := Elkies28.K28Q020.datum283.exponent
  root0 := Elkies28.K28Q020.datum283.root
  root1 := Elkies28.K28Q020.datum284.root
  root2 := Elkies28.K28Q020.datum285.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25700, by decide⟩ ⟨25701, by decide⟩ ⟨25702, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137938) = [(25700, 2), (25701, 2), (25702, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum283 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum284 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum285 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum283 (mem128 Elkies28.K28Q020.datum283 hm0) ⟨25700, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum284 (mem128 Elkies28.K28Q020.datum284 hm1) ⟨25701, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum285 (mem128 Elkies28.K28Q020.datum285 hm2) ⟨25702, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137938

namespace Row137939
local instance : Fact (Nat.Prime 296129) := ⟨Elkies28.K28Q020.datum291.prime⟩
noncomputable def split : SplitData 296129 where
  t0 := Elkies28.K28Q020.datum291.translatedRoot
  t1 := Elkies28.K28Q020.datum292.translatedRoot
  t2 := Elkies28.K28Q020.datum293.translatedRoot
  exponent := Elkies28.K28Q020.datum291.exponent
  root0 := Elkies28.K28Q020.datum291.root
  root1 := Elkies28.K28Q020.datum292.root
  root2 := Elkies28.K28Q020.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25708, by decide⟩ ⟨25709, by decide⟩ ⟨25710, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137939) = [(25708, 2), (25709, 2), (25710, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum291 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum292 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum293 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum291 (mem128 Elkies28.K28Q020.datum291 hm0) ⟨25708, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum292 (mem128 Elkies28.K28Q020.datum292 hm1) ⟨25709, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum293 (mem128 Elkies28.K28Q020.datum293 hm2) ⟨25710, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137939

namespace Row137940
local instance : Fact (Nat.Prime 296213) := ⟨Elkies28.K28Q020.datum297.prime⟩
noncomputable def split : SplitData 296213 where
  t0 := Elkies28.K28Q020.datum297.translatedRoot
  t1 := Elkies28.K28Q020.datum298.translatedRoot
  t2 := Elkies28.K28Q020.datum299.translatedRoot
  exponent := Elkies28.K28Q020.datum297.exponent
  root0 := Elkies28.K28Q020.datum297.root
  root1 := Elkies28.K28Q020.datum298.root
  root2 := Elkies28.K28Q020.datum299.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25714, by decide⟩ ⟨25715, by decide⟩ ⟨25716, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137940) = [(25714, 2), (25715, 2), (25716, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum297 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum298 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum299 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum297 (mem128 Elkies28.K28Q020.datum297 hm0) ⟨25714, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum298 (mem128 Elkies28.K28Q020.datum298 hm1) ⟨25715, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum299 (mem128 Elkies28.K28Q020.datum299 hm2) ⟨25716, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137940

namespace Row137941
local instance : Fact (Nat.Prime 296221) := ⟨Elkies28.K28Q020.datum300.prime⟩
noncomputable def split : SplitData 296221 where
  t0 := Elkies28.K28Q020.datum300.translatedRoot
  t1 := Elkies28.K28Q020.datum301.translatedRoot
  t2 := Elkies28.K28Q020.datum302.translatedRoot
  exponent := Elkies28.K28Q020.datum300.exponent
  root0 := Elkies28.K28Q020.datum300.root
  root1 := Elkies28.K28Q020.datum301.root
  root2 := Elkies28.K28Q020.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25717, by decide⟩ ⟨25718, by decide⟩ ⟨25719, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137941) = [(25717, 2), (25718, 2), (25719, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum300 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum301 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum302 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum300 (mem128 Elkies28.K28Q020.datum300 hm0) ⟨25717, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum301 (mem128 Elkies28.K28Q020.datum301 hm1) ⟨25718, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum302 (mem128 Elkies28.K28Q020.datum302 hm2) ⟨25719, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137941

namespace Row137942
local instance : Fact (Nat.Prime 296237) := ⟨Elkies28.K28Q020.datum303.prime⟩
noncomputable def split : SplitData 296237 where
  t0 := Elkies28.K28Q020.datum303.translatedRoot
  t1 := Elkies28.K28Q020.datum304.translatedRoot
  t2 := Elkies28.K28Q020.datum305.translatedRoot
  exponent := Elkies28.K28Q020.datum303.exponent
  root0 := Elkies28.K28Q020.datum303.root
  root1 := Elkies28.K28Q020.datum304.root
  root2 := Elkies28.K28Q020.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25720, by decide⟩ ⟨25721, by decide⟩ ⟨25722, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137942) = [(25720, 2), (25721, 2), (25722, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum303 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum304 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum305 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum303 (mem128 Elkies28.K28Q020.datum303 hm0) ⟨25720, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum304 (mem128 Elkies28.K28Q020.datum304 hm1) ⟨25721, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum305 (mem128 Elkies28.K28Q020.datum305 hm2) ⟨25722, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137942

namespace Row137943
local instance : Fact (Nat.Prime 296353) := ⟨Elkies28.K28Q020.datum313.prime⟩
noncomputable def split : SplitData 296353 where
  t0 := Elkies28.K28Q020.datum313.translatedRoot
  t1 := Elkies28.K28Q020.datum314.translatedRoot
  t2 := Elkies28.K28Q020.datum315.translatedRoot
  exponent := Elkies28.K28Q020.datum313.exponent
  root0 := Elkies28.K28Q020.datum313.root
  root1 := Elkies28.K28Q020.datum314.root
  root2 := Elkies28.K28Q020.datum315.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25730, by decide⟩ ⟨25731, by decide⟩ ⟨25732, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137943) = [(25730, 2), (25731, 2), (25732, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum313 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum314 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum315 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum313 (mem128 Elkies28.K28Q020.datum313 hm0) ⟨25730, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum314 (mem128 Elkies28.K28Q020.datum314 hm1) ⟨25731, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum315 (mem128 Elkies28.K28Q020.datum315 hm2) ⟨25732, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137943

namespace Row137944
local instance : Fact (Nat.Prime 296477) := ⟨Elkies28.K28Q020.datum319.prime⟩
noncomputable def split : SplitData 296477 where
  t0 := Elkies28.K28Q020.datum319.translatedRoot
  t1 := Elkies28.K28Q020.datum320.translatedRoot
  t2 := Elkies28.K28Q020.datum321.translatedRoot
  exponent := Elkies28.K28Q020.datum319.exponent
  root0 := Elkies28.K28Q020.datum319.root
  root1 := Elkies28.K28Q020.datum320.root
  root2 := Elkies28.K28Q020.datum321.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25736, by decide⟩ ⟨25737, by decide⟩ ⟨25738, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137944) = [(25736, 2), (25737, 2), (25738, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum319 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum320 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum321 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum319 (mem128 Elkies28.K28Q020.datum319 hm0) ⟨25736, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum320 (mem128 Elkies28.K28Q020.datum320 hm1) ⟨25737, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum321 (mem128 Elkies28.K28Q020.datum321 hm2) ⟨25738, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137944

namespace Row137945
local instance : Fact (Nat.Prime 296479) := ⟨Elkies28.K28Q020.datum322.prime⟩
noncomputable def split : SplitData 296479 where
  t0 := Elkies28.K28Q020.datum322.translatedRoot
  t1 := Elkies28.K28Q020.datum323.translatedRoot
  t2 := Elkies28.K28Q020.datum324.translatedRoot
  exponent := Elkies28.K28Q020.datum322.exponent
  root0 := Elkies28.K28Q020.datum322.root
  root1 := Elkies28.K28Q020.datum323.root
  root2 := Elkies28.K28Q020.datum324.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25739, by decide⟩ ⟨25740, by decide⟩ ⟨25741, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137945) = [(25739, 2), (25740, 2), (25741, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum322 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum323 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum324 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum322 (mem128 Elkies28.K28Q020.datum322 hm0) ⟨25739, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum323 (mem128 Elkies28.K28Q020.datum323 hm1) ⟨25740, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum324 (mem128 Elkies28.K28Q020.datum324 hm2) ⟨25741, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137945

namespace Row137946
local instance : Fact (Nat.Prime 296489) := ⟨Elkies28.K28Q020.datum325.prime⟩
noncomputable def split : SplitData 296489 where
  t0 := Elkies28.K28Q020.datum325.translatedRoot
  t1 := Elkies28.K28Q020.datum326.translatedRoot
  t2 := Elkies28.K28Q020.datum327.translatedRoot
  exponent := Elkies28.K28Q020.datum325.exponent
  root0 := Elkies28.K28Q020.datum325.root
  root1 := Elkies28.K28Q020.datum326.root
  root2 := Elkies28.K28Q020.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25742, by decide⟩ ⟨25743, by decide⟩ ⟨25744, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137946) = [(25742, 2), (25743, 2), (25744, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum325 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum326 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum327 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum325 (mem128 Elkies28.K28Q020.datum325 hm0) ⟨25742, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum326 (mem128 Elkies28.K28Q020.datum326 hm1) ⟨25743, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum327 (mem128 Elkies28.K28Q020.datum327 hm2) ⟨25744, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137946

namespace Row137947
local instance : Fact (Nat.Prime 296507) := ⟨Elkies28.K28Q020.datum329.prime⟩
noncomputable def split : SplitData 296507 where
  t0 := Elkies28.K28Q020.datum329.translatedRoot
  t1 := Elkies28.K28Q020.datum330.translatedRoot
  t2 := Elkies28.K28Q020.datum331.translatedRoot
  exponent := Elkies28.K28Q020.datum329.exponent
  root0 := Elkies28.K28Q020.datum329.root
  root1 := Elkies28.K28Q020.datum330.root
  root2 := Elkies28.K28Q020.datum331.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 137947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨25746, by decide⟩ ⟨25747, by decide⟩ ⟨25748, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 137947) = [(25746, 2), (25747, 2), (25748, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum329 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum330 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q020.datum331 ∈ Elkies28.K28C128.rawData := by simp [Elkies28.K28C128.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q020.datum329 (mem128 Elkies28.K28Q020.datum329 hm0) ⟨25746, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum330 (mem128 Elkies28.K28Q020.datum330 hm1) ⟨25747, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q020.datum331 (mem128 Elkies28.K28Q020.datum331 hm2) ⟨25748, by decide⟩ (by rfl)]
    exact split.class_relation

end Row137947

def part000 : List (Fin 149155) := [rowFin 137848, rowFin 137849, rowFin 137850, rowFin 137851, rowFin 137852, rowFin 137853, rowFin 137854, rowFin 137855, rowFin 137856, rowFin 137857]

def part001 : List (Fin 149155) := [rowFin 137858, rowFin 137859, rowFin 137860, rowFin 137861, rowFin 137862, rowFin 137863, rowFin 137864, rowFin 137865, rowFin 137866, rowFin 137867]

def part002 : List (Fin 149155) := [rowFin 137868, rowFin 137869, rowFin 137870, rowFin 137871, rowFin 137872, rowFin 137873, rowFin 137874, rowFin 137875, rowFin 137876, rowFin 137877]

def part003 : List (Fin 149155) := [rowFin 137878, rowFin 137879, rowFin 137880, rowFin 137881, rowFin 137882, rowFin 137883, rowFin 137884, rowFin 137885, rowFin 137886, rowFin 137887]

def part004 : List (Fin 149155) := [rowFin 137888, rowFin 137889, rowFin 137890, rowFin 137891, rowFin 137892, rowFin 137893, rowFin 137894, rowFin 137895, rowFin 137896, rowFin 137897]

def part005 : List (Fin 149155) := [rowFin 137898, rowFin 137899, rowFin 137900, rowFin 137901, rowFin 137902, rowFin 137903, rowFin 137904, rowFin 137905, rowFin 137906, rowFin 137907]

def part006 : List (Fin 149155) := [rowFin 137908, rowFin 137909, rowFin 137910, rowFin 137911, rowFin 137912, rowFin 137913, rowFin 137914, rowFin 137915, rowFin 137916, rowFin 137917]

def part007 : List (Fin 149155) := [rowFin 137918, rowFin 137919, rowFin 137920, rowFin 137921, rowFin 137922, rowFin 137923, rowFin 137924, rowFin 137925, rowFin 137926, rowFin 137927]

def part008 : List (Fin 149155) := [rowFin 137928, rowFin 137929, rowFin 137930, rowFin 137931, rowFin 137932, rowFin 137933, rowFin 137934, rowFin 137935, rowFin 137936, rowFin 137937]

def part009 : List (Fin 149155) := [rowFin 137938, rowFin 137939, rowFin 137940, rowFin 137941, rowFin 137942, rowFin 137943, rowFin 137944, rowFin 137945, rowFin 137946, rowFin 137947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137848.done (And.intro Row137849.done (And.intro Row137850.done (And.intro Row137851.done (And.intro Row137852.done (And.intro Row137853.done (And.intro Row137854.done (And.intro Row137855.done (And.intro Row137856.done (Row137857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137858.done (And.intro Row137859.done (And.intro Row137860.done (And.intro Row137861.done (And.intro Row137862.done (And.intro Row137863.done (And.intro Row137864.done (And.intro Row137865.done (And.intro Row137866.done (Row137867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137868.done (And.intro Row137869.done (And.intro Row137870.done (And.intro Row137871.done (And.intro Row137872.done (And.intro Row137873.done (And.intro Row137874.done (And.intro Row137875.done (And.intro Row137876.done (Row137877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137878.done (And.intro Row137879.done (And.intro Row137880.done (And.intro Row137881.done (And.intro Row137882.done (And.intro Row137883.done (And.intro Row137884.done (And.intro Row137885.done (And.intro Row137886.done (Row137887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137888.done (And.intro Row137889.done (And.intro Row137890.done (And.intro Row137891.done (And.intro Row137892.done (And.intro Row137893.done (And.intro Row137894.done (And.intro Row137895.done (And.intro Row137896.done (Row137897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137898.done (And.intro Row137899.done (And.intro Row137900.done (And.intro Row137901.done (And.intro Row137902.done (And.intro Row137903.done (And.intro Row137904.done (And.intro Row137905.done (And.intro Row137906.done (Row137907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137908.done (And.intro Row137909.done (And.intro Row137910.done (And.intro Row137911.done (And.intro Row137912.done (And.intro Row137913.done (And.intro Row137914.done (And.intro Row137915.done (And.intro Row137916.done (Row137917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137918.done (And.intro Row137919.done (And.intro Row137920.done (And.intro Row137921.done (And.intro Row137922.done (And.intro Row137923.done (And.intro Row137924.done (And.intro Row137925.done (And.intro Row137926.done (Row137927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137928.done (And.intro Row137929.done (And.intro Row137930.done (And.intro Row137931.done (And.intro Row137932.done (And.intro Row137933.done (And.intro Row137934.done (And.intro Row137935.done (And.intro Row137936.done (Row137937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row137938.done (And.intro Row137939.done (And.intro Row137940.done (And.intro Row137941.done (And.intro Row137942.done (And.intro Row137943.done (And.intro Row137944.done (And.intro Row137945.done (And.intro Row137946.done (Row137947.done)))))))))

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
end Elkies28.ScalarShards.G043
