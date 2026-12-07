import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Q028
import roots.K28Q029

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G049
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem144 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C144.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))))))))))))))

private lemma mem145 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C145.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))))))))))

private lemma mem146 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C146.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N002.rawData,
    Elkies28.K28T00N018.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))))))))

namespace Row138448
local instance : Fact (Nat.Prime 335477) := ⟨Elkies28.K28Q028.datum189.prime⟩
noncomputable def split : SplitData 335477 where
  t0 := Elkies28.K28Q028.datum189.translatedRoot
  t1 := Elkies28.K28Q028.datum190.translatedRoot
  t2 := Elkies28.K28Q028.datum191.translatedRoot
  exponent := Elkies28.K28Q028.datum189.exponent
  root0 := Elkies28.K28Q028.datum189.root
  root1 := Elkies28.K28Q028.datum190.root
  root2 := Elkies28.K28Q028.datum191.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138448)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28806, by decide⟩ ⟨28807, by decide⟩ ⟨28808, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138448) = [(28806, 2), (28807, 2), (28808, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum189 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum190 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum191 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum189 (mem144 Elkies28.K28Q028.datum189 hm0) ⟨28806, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum190 (mem144 Elkies28.K28Q028.datum190 hm1) ⟨28807, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum191 (mem144 Elkies28.K28Q028.datum191 hm2) ⟨28808, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138448

namespace Row138449
local instance : Fact (Nat.Prime 335507) := ⟨Elkies28.K28Q028.datum192.prime⟩
noncomputable def split : SplitData 335507 where
  t0 := Elkies28.K28Q028.datum192.translatedRoot
  t1 := Elkies28.K28Q028.datum193.translatedRoot
  t2 := Elkies28.K28Q028.datum194.translatedRoot
  exponent := Elkies28.K28Q028.datum192.exponent
  root0 := Elkies28.K28Q028.datum192.root
  root1 := Elkies28.K28Q028.datum193.root
  root2 := Elkies28.K28Q028.datum194.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138449)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28809, by decide⟩ ⟨28810, by decide⟩ ⟨28811, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138449) = [(28809, 2), (28810, 2), (28811, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum192 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum193 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum194 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum192 (mem144 Elkies28.K28Q028.datum192 hm0) ⟨28809, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum193 (mem144 Elkies28.K28Q028.datum193 hm1) ⟨28810, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum194 (mem144 Elkies28.K28Q028.datum194 hm2) ⟨28811, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138449

namespace Row138450
local instance : Fact (Nat.Prime 335681) := ⟨Elkies28.K28Q028.datum205.prime⟩
noncomputable def split : SplitData 335681 where
  t0 := Elkies28.K28Q028.datum205.translatedRoot
  t1 := Elkies28.K28Q028.datum206.translatedRoot
  t2 := Elkies28.K28Q028.datum207.translatedRoot
  exponent := Elkies28.K28Q028.datum205.exponent
  root0 := Elkies28.K28Q028.datum205.root
  root1 := Elkies28.K28Q028.datum206.root
  root2 := Elkies28.K28Q028.datum207.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138450)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28822, by decide⟩ ⟨28823, by decide⟩ ⟨28824, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138450) = [(28822, 2), (28823, 2), (28824, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum205 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum206 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum207 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum205 (mem144 Elkies28.K28Q028.datum205 hm0) ⟨28822, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum206 (mem144 Elkies28.K28Q028.datum206 hm1) ⟨28823, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum207 (mem144 Elkies28.K28Q028.datum207 hm2) ⟨28824, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138450

namespace Row138451
local instance : Fact (Nat.Prime 335821) := ⟨Elkies28.K28Q028.datum215.prime⟩
noncomputable def split : SplitData 335821 where
  t0 := Elkies28.K28Q028.datum215.translatedRoot
  t1 := Elkies28.K28Q028.datum216.translatedRoot
  t2 := Elkies28.K28Q028.datum217.translatedRoot
  exponent := Elkies28.K28Q028.datum215.exponent
  root0 := Elkies28.K28Q028.datum215.root
  root1 := Elkies28.K28Q028.datum216.root
  root2 := Elkies28.K28Q028.datum217.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138451)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28832, by decide⟩ ⟨28833, by decide⟩ ⟨28834, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138451) = [(28832, 2), (28833, 2), (28834, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum215 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum216 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum217 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum215 (mem144 Elkies28.K28Q028.datum215 hm0) ⟨28832, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum216 (mem144 Elkies28.K28Q028.datum216 hm1) ⟨28833, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum217 (mem144 Elkies28.K28Q028.datum217 hm2) ⟨28834, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138451

namespace Row138452
local instance : Fact (Nat.Prime 335897) := ⟨Elkies28.K28Q028.datum220.prime⟩
noncomputable def split : SplitData 335897 where
  t0 := Elkies28.K28Q028.datum220.translatedRoot
  t1 := Elkies28.K28Q028.datum221.translatedRoot
  t2 := Elkies28.K28Q028.datum222.translatedRoot
  exponent := Elkies28.K28Q028.datum220.exponent
  root0 := Elkies28.K28Q028.datum220.root
  root1 := Elkies28.K28Q028.datum221.root
  root2 := Elkies28.K28Q028.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138452)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28837, by decide⟩ ⟨28838, by decide⟩ ⟨28839, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138452) = [(28837, 2), (28838, 2), (28839, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum220 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum221 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum222 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum220 (mem144 Elkies28.K28Q028.datum220 hm0) ⟨28837, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum221 (mem144 Elkies28.K28Q028.datum221 hm1) ⟨28838, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum222 (mem144 Elkies28.K28Q028.datum222 hm2) ⟨28839, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138452

namespace Row138453
local instance : Fact (Nat.Prime 336109) := ⟨Elkies28.K28Q028.datum227.prime⟩
noncomputable def split : SplitData 336109 where
  t0 := Elkies28.K28Q028.datum227.translatedRoot
  t1 := Elkies28.K28Q028.datum228.translatedRoot
  t2 := Elkies28.K28Q028.datum229.translatedRoot
  exponent := Elkies28.K28Q028.datum227.exponent
  root0 := Elkies28.K28Q028.datum227.root
  root1 := Elkies28.K28Q028.datum228.root
  root2 := Elkies28.K28Q028.datum229.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138453)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28844, by decide⟩ ⟨28845, by decide⟩ ⟨28846, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138453) = [(28844, 2), (28845, 2), (28846, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum227 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum228 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum229 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum227 (mem144 Elkies28.K28Q028.datum227 hm0) ⟨28844, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum228 (mem144 Elkies28.K28Q028.datum228 hm1) ⟨28845, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum229 (mem144 Elkies28.K28Q028.datum229 hm2) ⟨28846, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138453

namespace Row138454
local instance : Fact (Nat.Prime 336199) := ⟨Elkies28.K28Q028.datum236.prime⟩
noncomputable def split : SplitData 336199 where
  t0 := Elkies28.K28Q028.datum236.translatedRoot
  t1 := Elkies28.K28Q028.datum237.translatedRoot
  t2 := Elkies28.K28Q028.datum238.translatedRoot
  exponent := Elkies28.K28Q028.datum236.exponent
  root0 := Elkies28.K28Q028.datum236.root
  root1 := Elkies28.K28Q028.datum237.root
  root2 := Elkies28.K28Q028.datum238.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138454)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28853, by decide⟩ ⟨28854, by decide⟩ ⟨28855, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138454) = [(28853, 2), (28854, 2), (28855, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum236 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum237 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum238 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum236 (mem144 Elkies28.K28Q028.datum236 hm0) ⟨28853, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum237 (mem144 Elkies28.K28Q028.datum237 hm1) ⟨28854, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum238 (mem144 Elkies28.K28Q028.datum238 hm2) ⟨28855, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138454

namespace Row138455
local instance : Fact (Nat.Prime 336223) := ⟨Elkies28.K28Q028.datum240.prime⟩
noncomputable def split : SplitData 336223 where
  t0 := Elkies28.K28Q028.datum240.translatedRoot
  t1 := Elkies28.K28Q028.datum241.translatedRoot
  t2 := Elkies28.K28Q028.datum242.translatedRoot
  exponent := Elkies28.K28Q028.datum240.exponent
  root0 := Elkies28.K28Q028.datum240.root
  root1 := Elkies28.K28Q028.datum241.root
  root2 := Elkies28.K28Q028.datum242.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138455)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28857, by decide⟩ ⟨28858, by decide⟩ ⟨28859, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138455) = [(28857, 2), (28858, 2), (28859, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum240 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum241 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum242 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum240 (mem144 Elkies28.K28Q028.datum240 hm0) ⟨28857, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum241 (mem144 Elkies28.K28Q028.datum241 hm1) ⟨28858, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum242 (mem144 Elkies28.K28Q028.datum242 hm2) ⟨28859, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138455

namespace Row138456
local instance : Fact (Nat.Prime 336227) := ⟨Elkies28.K28Q028.datum243.prime⟩
noncomputable def split : SplitData 336227 where
  t0 := Elkies28.K28Q028.datum243.translatedRoot
  t1 := Elkies28.K28Q028.datum244.translatedRoot
  t2 := Elkies28.K28Q028.datum245.translatedRoot
  exponent := Elkies28.K28Q028.datum243.exponent
  root0 := Elkies28.K28Q028.datum243.root
  root1 := Elkies28.K28Q028.datum244.root
  root2 := Elkies28.K28Q028.datum245.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138456)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28860, by decide⟩ ⟨28861, by decide⟩ ⟨28862, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138456) = [(28860, 2), (28861, 2), (28862, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum243 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum244 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum245 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum243 (mem144 Elkies28.K28Q028.datum243 hm0) ⟨28860, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum244 (mem144 Elkies28.K28Q028.datum244 hm1) ⟨28861, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum245 (mem144 Elkies28.K28Q028.datum245 hm2) ⟨28862, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138456

namespace Row138457
local instance : Fact (Nat.Prime 336373) := ⟨Elkies28.K28Q028.datum252.prime⟩
noncomputable def split : SplitData 336373 where
  t0 := Elkies28.K28Q028.datum252.translatedRoot
  t1 := Elkies28.K28Q028.datum253.translatedRoot
  t2 := Elkies28.K28Q028.datum254.translatedRoot
  exponent := Elkies28.K28Q028.datum252.exponent
  root0 := Elkies28.K28Q028.datum252.root
  root1 := Elkies28.K28Q028.datum253.root
  root2 := Elkies28.K28Q028.datum254.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138457)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28869, by decide⟩ ⟨28870, by decide⟩ ⟨28871, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138457) = [(28869, 2), (28870, 2), (28871, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum252 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum253 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum254 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum252 (mem144 Elkies28.K28Q028.datum252 hm0) ⟨28869, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum253 (mem144 Elkies28.K28Q028.datum253 hm1) ⟨28870, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum254 (mem144 Elkies28.K28Q028.datum254 hm2) ⟨28871, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138457

namespace Row138458
local instance : Fact (Nat.Prime 336437) := ⟨Elkies28.K28Q028.datum257.prime⟩
noncomputable def split : SplitData 336437 where
  t0 := Elkies28.K28Q028.datum257.translatedRoot
  t1 := Elkies28.K28Q028.datum258.translatedRoot
  t2 := Elkies28.K28Q028.datum259.translatedRoot
  exponent := Elkies28.K28Q028.datum257.exponent
  root0 := Elkies28.K28Q028.datum257.root
  root1 := Elkies28.K28Q028.datum258.root
  root2 := Elkies28.K28Q028.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138458)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28874, by decide⟩ ⟨28875, by decide⟩ ⟨28876, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138458) = [(28874, 2), (28875, 2), (28876, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum257 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum258 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum259 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum257 (mem144 Elkies28.K28Q028.datum257 hm0) ⟨28874, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum258 (mem144 Elkies28.K28Q028.datum258 hm1) ⟨28875, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum259 (mem144 Elkies28.K28Q028.datum259 hm2) ⟨28876, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138458

namespace Row138459
local instance : Fact (Nat.Prime 336491) := ⟨Elkies28.K28Q028.datum260.prime⟩
noncomputable def split : SplitData 336491 where
  t0 := Elkies28.K28Q028.datum260.translatedRoot
  t1 := Elkies28.K28Q028.datum261.translatedRoot
  t2 := Elkies28.K28Q028.datum262.translatedRoot
  exponent := Elkies28.K28Q028.datum260.exponent
  root0 := Elkies28.K28Q028.datum260.root
  root1 := Elkies28.K28Q028.datum261.root
  root2 := Elkies28.K28Q028.datum262.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138459)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28877, by decide⟩ ⟨28878, by decide⟩ ⟨28879, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138459) = [(28877, 2), (28878, 2), (28879, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum260 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum261 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum262 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum260 (mem144 Elkies28.K28Q028.datum260 hm0) ⟨28877, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum261 (mem144 Elkies28.K28Q028.datum261 hm1) ⟨28878, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum262 (mem144 Elkies28.K28Q028.datum262 hm2) ⟨28879, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138459

namespace Row138460
local instance : Fact (Nat.Prime 336571) := ⟨Elkies28.K28Q028.datum267.prime⟩
noncomputable def split : SplitData 336571 where
  t0 := Elkies28.K28Q028.datum267.translatedRoot
  t1 := Elkies28.K28Q028.datum268.translatedRoot
  t2 := Elkies28.K28Q028.datum269.translatedRoot
  exponent := Elkies28.K28Q028.datum267.exponent
  root0 := Elkies28.K28Q028.datum267.root
  root1 := Elkies28.K28Q028.datum268.root
  root2 := Elkies28.K28Q028.datum269.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138460)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28884, by decide⟩ ⟨28885, by decide⟩ ⟨28886, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138460) = [(28884, 2), (28885, 2), (28886, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum267 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum268 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum269 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum267 (mem144 Elkies28.K28Q028.datum267 hm0) ⟨28884, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum268 (mem144 Elkies28.K28Q028.datum268 hm1) ⟨28885, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum269 (mem144 Elkies28.K28Q028.datum269 hm2) ⟨28886, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138460

namespace Row138461
local instance : Fact (Nat.Prime 336593) := ⟨Elkies28.K28Q028.datum272.prime⟩
noncomputable def split : SplitData 336593 where
  t0 := Elkies28.K28Q028.datum272.translatedRoot
  t1 := Elkies28.K28Q028.datum273.translatedRoot
  t2 := Elkies28.K28Q028.datum274.translatedRoot
  exponent := Elkies28.K28Q028.datum272.exponent
  root0 := Elkies28.K28Q028.datum272.root
  root1 := Elkies28.K28Q028.datum273.root
  root2 := Elkies28.K28Q028.datum274.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138461)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28889, by decide⟩ ⟨28890, by decide⟩ ⟨28891, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138461) = [(28889, 2), (28890, 2), (28891, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum272 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum273 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum274 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum272 (mem144 Elkies28.K28Q028.datum272 hm0) ⟨28889, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum273 (mem144 Elkies28.K28Q028.datum273 hm1) ⟨28890, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum274 (mem144 Elkies28.K28Q028.datum274 hm2) ⟨28891, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138461

namespace Row138462
local instance : Fact (Nat.Prime 336649) := ⟨Elkies28.K28Q028.datum279.prime⟩
noncomputable def split : SplitData 336649 where
  t0 := Elkies28.K28Q028.datum279.translatedRoot
  t1 := Elkies28.K28Q028.datum280.translatedRoot
  t2 := Elkies28.K28Q028.datum281.translatedRoot
  exponent := Elkies28.K28Q028.datum279.exponent
  root0 := Elkies28.K28Q028.datum279.root
  root1 := Elkies28.K28Q028.datum280.root
  root2 := Elkies28.K28Q028.datum281.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138462)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28896, by decide⟩ ⟨28897, by decide⟩ ⟨28898, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138462) = [(28896, 2), (28897, 2), (28898, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum279 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum280 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum281 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum279 (mem144 Elkies28.K28Q028.datum279 hm0) ⟨28896, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum280 (mem144 Elkies28.K28Q028.datum280 hm1) ⟨28897, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum281 (mem144 Elkies28.K28Q028.datum281 hm2) ⟨28898, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138462

namespace Row138463
local instance : Fact (Nat.Prime 336689) := ⟨Elkies28.K28Q028.datum284.prime⟩
noncomputable def split : SplitData 336689 where
  t0 := Elkies28.K28Q028.datum284.translatedRoot
  t1 := Elkies28.K28Q028.datum285.translatedRoot
  t2 := Elkies28.K28Q028.datum286.translatedRoot
  exponent := Elkies28.K28Q028.datum284.exponent
  root0 := Elkies28.K28Q028.datum284.root
  root1 := Elkies28.K28Q028.datum285.root
  root2 := Elkies28.K28Q028.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138463)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28901, by decide⟩ ⟨28902, by decide⟩ ⟨28903, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138463) = [(28901, 2), (28902, 2), (28903, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum284 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum285 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum286 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum284 (mem144 Elkies28.K28Q028.datum284 hm0) ⟨28901, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum285 (mem144 Elkies28.K28Q028.datum285 hm1) ⟨28902, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum286 (mem144 Elkies28.K28Q028.datum286 hm2) ⟨28903, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138463

namespace Row138464
local instance : Fact (Nat.Prime 336961) := ⟨Elkies28.K28Q028.datum300.prime⟩
noncomputable def split : SplitData 336961 where
  t0 := Elkies28.K28Q028.datum300.translatedRoot
  t1 := Elkies28.K28Q028.datum301.translatedRoot
  t2 := Elkies28.K28Q028.datum302.translatedRoot
  exponent := Elkies28.K28Q028.datum300.exponent
  root0 := Elkies28.K28Q028.datum300.root
  root1 := Elkies28.K28Q028.datum301.root
  root2 := Elkies28.K28Q028.datum302.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138464)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28917, by decide⟩ ⟨28918, by decide⟩ ⟨28919, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138464) = [(28917, 2), (28918, 2), (28919, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum300 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum301 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum302 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum300 (mem144 Elkies28.K28Q028.datum300 hm0) ⟨28917, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum301 (mem144 Elkies28.K28Q028.datum301 hm1) ⟨28918, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum302 (mem144 Elkies28.K28Q028.datum302 hm2) ⟨28919, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138464

namespace Row138465
local instance : Fact (Nat.Prime 336977) := ⟨Elkies28.K28Q028.datum303.prime⟩
noncomputable def split : SplitData 336977 where
  t0 := Elkies28.K28Q028.datum303.translatedRoot
  t1 := Elkies28.K28Q028.datum304.translatedRoot
  t2 := Elkies28.K28Q028.datum305.translatedRoot
  exponent := Elkies28.K28Q028.datum303.exponent
  root0 := Elkies28.K28Q028.datum303.root
  root1 := Elkies28.K28Q028.datum304.root
  root2 := Elkies28.K28Q028.datum305.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138465)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28920, by decide⟩ ⟨28921, by decide⟩ ⟨28922, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138465) = [(28920, 2), (28921, 2), (28922, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum303 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum304 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum305 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum303 (mem144 Elkies28.K28Q028.datum303 hm0) ⟨28920, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum304 (mem144 Elkies28.K28Q028.datum304 hm1) ⟨28921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum305 (mem144 Elkies28.K28Q028.datum305 hm2) ⟨28922, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138465

namespace Row138466
local instance : Fact (Nat.Prime 337121) := ⟨Elkies28.K28Q028.datum317.prime⟩
noncomputable def split : SplitData 337121 where
  t0 := Elkies28.K28Q028.datum317.translatedRoot
  t1 := Elkies28.K28Q028.datum318.translatedRoot
  t2 := Elkies28.K28Q028.datum319.translatedRoot
  exponent := Elkies28.K28Q028.datum317.exponent
  root0 := Elkies28.K28Q028.datum317.root
  root1 := Elkies28.K28Q028.datum318.root
  root2 := Elkies28.K28Q028.datum319.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138466)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28934, by decide⟩ ⟨28935, by decide⟩ ⟨28936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138466) = [(28934, 2), (28935, 2), (28936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum317 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum318 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum319 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum317 (mem144 Elkies28.K28Q028.datum317 hm0) ⟨28934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum318 (mem144 Elkies28.K28Q028.datum318 hm1) ⟨28935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum319 (mem144 Elkies28.K28Q028.datum319 hm2) ⟨28936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138466

namespace Row138467
local instance : Fact (Nat.Prime 337261) := ⟨Elkies28.K28Q028.datum323.prime⟩
noncomputable def split : SplitData 337261 where
  t0 := Elkies28.K28Q028.datum323.translatedRoot
  t1 := Elkies28.K28Q028.datum324.translatedRoot
  t2 := Elkies28.K28Q028.datum325.translatedRoot
  exponent := Elkies28.K28Q028.datum323.exponent
  root0 := Elkies28.K28Q028.datum323.root
  root1 := Elkies28.K28Q028.datum324.root
  root2 := Elkies28.K28Q028.datum325.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138467)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28940, by decide⟩ ⟨28941, by decide⟩ ⟨28942, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138467) = [(28940, 2), (28941, 2), (28942, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum323 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum324 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum325 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum323 (mem144 Elkies28.K28Q028.datum323 hm0) ⟨28940, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum324 (mem144 Elkies28.K28Q028.datum324 hm1) ⟨28941, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum325 (mem144 Elkies28.K28Q028.datum325 hm2) ⟨28942, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138467

namespace Row138468
local instance : Fact (Nat.Prime 337301) := ⟨Elkies28.K28Q028.datum328.prime⟩
noncomputable def split : SplitData 337301 where
  t0 := Elkies28.K28Q028.datum328.translatedRoot
  t1 := Elkies28.K28Q028.datum329.translatedRoot
  t2 := Elkies28.K28Q028.datum330.translatedRoot
  exponent := Elkies28.K28Q028.datum328.exponent
  root0 := Elkies28.K28Q028.datum328.root
  root1 := Elkies28.K28Q028.datum329.root
  root2 := Elkies28.K28Q028.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138468)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28945, by decide⟩ ⟨28946, by decide⟩ ⟨28947, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138468) = [(28945, 2), (28946, 2), (28947, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum328 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum329 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum330 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum328 (mem144 Elkies28.K28Q028.datum328 hm0) ⟨28945, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum329 (mem144 Elkies28.K28Q028.datum329 hm1) ⟨28946, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum330 (mem144 Elkies28.K28Q028.datum330 hm2) ⟨28947, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138468

namespace Row138469
local instance : Fact (Nat.Prime 337349) := ⟨Elkies28.K28Q028.datum332.prime⟩
noncomputable def split : SplitData 337349 where
  t0 := Elkies28.K28Q028.datum332.translatedRoot
  t1 := Elkies28.K28Q028.datum333.translatedRoot
  t2 := Elkies28.K28Q028.datum334.translatedRoot
  exponent := Elkies28.K28Q028.datum332.exponent
  root0 := Elkies28.K28Q028.datum332.root
  root1 := Elkies28.K28Q028.datum333.root
  root2 := Elkies28.K28Q028.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138469)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28949, by decide⟩ ⟨28950, by decide⟩ ⟨28951, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138469) = [(28949, 2), (28950, 2), (28951, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum332 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum333 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum334 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum332 (mem144 Elkies28.K28Q028.datum332 hm0) ⟨28949, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum333 (mem144 Elkies28.K28Q028.datum333 hm1) ⟨28950, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum334 (mem144 Elkies28.K28Q028.datum334 hm2) ⟨28951, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138469

namespace Row138470
local instance : Fact (Nat.Prime 337361) := ⟨Elkies28.K28Q028.datum335.prime⟩
noncomputable def split : SplitData 337361 where
  t0 := Elkies28.K28Q028.datum335.translatedRoot
  t1 := Elkies28.K28Q028.datum336.translatedRoot
  t2 := Elkies28.K28Q028.datum337.translatedRoot
  exponent := Elkies28.K28Q028.datum335.exponent
  root0 := Elkies28.K28Q028.datum335.root
  root1 := Elkies28.K28Q028.datum336.root
  root2 := Elkies28.K28Q028.datum337.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138470)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28952, by decide⟩ ⟨28953, by decide⟩ ⟨28954, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138470) = [(28952, 2), (28953, 2), (28954, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum335 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum336 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum337 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum335 (mem144 Elkies28.K28Q028.datum335 hm0) ⟨28952, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum336 (mem144 Elkies28.K28Q028.datum336 hm1) ⟨28953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum337 (mem144 Elkies28.K28Q028.datum337 hm2) ⟨28954, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138470

namespace Row138471
local instance : Fact (Nat.Prime 337367) := ⟨Elkies28.K28Q028.datum338.prime⟩
noncomputable def split : SplitData 337367 where
  t0 := Elkies28.K28Q028.datum338.translatedRoot
  t1 := Elkies28.K28Q028.datum339.translatedRoot
  t2 := Elkies28.K28Q028.datum340.translatedRoot
  exponent := Elkies28.K28Q028.datum338.exponent
  root0 := Elkies28.K28Q028.datum338.root
  root1 := Elkies28.K28Q028.datum339.root
  root2 := Elkies28.K28Q028.datum340.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138471)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28955, by decide⟩ ⟨28956, by decide⟩ ⟨28957, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138471) = [(28955, 2), (28956, 2), (28957, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum338 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum339 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum340 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum338 (mem144 Elkies28.K28Q028.datum338 hm0) ⟨28955, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum339 (mem144 Elkies28.K28Q028.datum339 hm1) ⟨28956, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum340 (mem144 Elkies28.K28Q028.datum340 hm2) ⟨28957, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138471

namespace Row138472
local instance : Fact (Nat.Prime 337511) := ⟨Elkies28.K28Q028.datum346.prime⟩
noncomputable def split : SplitData 337511 where
  t0 := Elkies28.K28Q028.datum346.translatedRoot
  t1 := Elkies28.K28Q028.datum347.translatedRoot
  t2 := Elkies28.K28Q028.datum348.translatedRoot
  exponent := Elkies28.K28Q028.datum346.exponent
  root0 := Elkies28.K28Q028.datum346.root
  root1 := Elkies28.K28Q028.datum347.root
  root2 := Elkies28.K28Q028.datum348.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138472)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28963, by decide⟩ ⟨28964, by decide⟩ ⟨28965, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138472) = [(28963, 2), (28964, 2), (28965, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum346 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum347 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum348 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum346 (mem144 Elkies28.K28Q028.datum346 hm0) ⟨28963, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum347 (mem144 Elkies28.K28Q028.datum347 hm1) ⟨28964, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum348 (mem144 Elkies28.K28Q028.datum348 hm2) ⟨28965, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138472

namespace Row138473
local instance : Fact (Nat.Prime 337541) := ⟨Elkies28.K28Q028.datum350.prime⟩
noncomputable def split : SplitData 337541 where
  t0 := Elkies28.K28Q028.datum350.translatedRoot
  t1 := Elkies28.K28Q028.datum351.translatedRoot
  t2 := Elkies28.K28Q028.datum352.translatedRoot
  exponent := Elkies28.K28Q028.datum350.exponent
  root0 := Elkies28.K28Q028.datum350.root
  root1 := Elkies28.K28Q028.datum351.root
  root2 := Elkies28.K28Q028.datum352.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138473)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28967, by decide⟩ ⟨28968, by decide⟩ ⟨28969, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138473) = [(28967, 2), (28968, 2), (28969, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum350 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum351 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum352 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum350 (mem144 Elkies28.K28Q028.datum350 hm0) ⟨28967, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum351 (mem144 Elkies28.K28Q028.datum351 hm1) ⟨28968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum352 (mem144 Elkies28.K28Q028.datum352 hm2) ⟨28969, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138473

namespace Row138474
local instance : Fact (Nat.Prime 337607) := ⟨Elkies28.K28Q028.datum355.prime⟩
noncomputable def split : SplitData 337607 where
  t0 := Elkies28.K28Q028.datum355.translatedRoot
  t1 := Elkies28.K28Q028.datum356.translatedRoot
  t2 := Elkies28.K28Q028.datum357.translatedRoot
  exponent := Elkies28.K28Q028.datum355.exponent
  root0 := Elkies28.K28Q028.datum355.root
  root1 := Elkies28.K28Q028.datum356.root
  root2 := Elkies28.K28Q028.datum357.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138474)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28972, by decide⟩ ⟨28973, by decide⟩ ⟨28974, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138474) = [(28972, 2), (28973, 2), (28974, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum355 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum356 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum357 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum355 (mem144 Elkies28.K28Q028.datum355 hm0) ⟨28972, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum356 (mem144 Elkies28.K28Q028.datum356 hm1) ⟨28973, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum357 (mem144 Elkies28.K28Q028.datum357 hm2) ⟨28974, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138474

namespace Row138475
local instance : Fact (Nat.Prime 337651) := ⟨Elkies28.K28Q028.datum359.prime⟩
noncomputable def split : SplitData 337651 where
  t0 := Elkies28.K28Q028.datum359.translatedRoot
  t1 := Elkies28.K28Q028.datum360.translatedRoot
  t2 := Elkies28.K28Q028.datum361.translatedRoot
  exponent := Elkies28.K28Q028.datum359.exponent
  root0 := Elkies28.K28Q028.datum359.root
  root1 := Elkies28.K28Q028.datum360.root
  root2 := Elkies28.K28Q028.datum361.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138475)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28976, by decide⟩ ⟨28977, by decide⟩ ⟨28978, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138475) = [(28976, 2), (28977, 2), (28978, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum359 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum360 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum361 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum359 (mem144 Elkies28.K28Q028.datum359 hm0) ⟨28976, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum360 (mem144 Elkies28.K28Q028.datum360 hm1) ⟨28977, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum361 (mem144 Elkies28.K28Q028.datum361 hm2) ⟨28978, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138475

namespace Row138476
local instance : Fact (Nat.Prime 337669) := ⟨Elkies28.K28Q028.datum362.prime⟩
noncomputable def split : SplitData 337669 where
  t0 := Elkies28.K28Q028.datum362.translatedRoot
  t1 := Elkies28.K28Q028.datum363.translatedRoot
  t2 := Elkies28.K28Q028.datum364.translatedRoot
  exponent := Elkies28.K28Q028.datum362.exponent
  root0 := Elkies28.K28Q028.datum362.root
  root1 := Elkies28.K28Q028.datum363.root
  root2 := Elkies28.K28Q028.datum364.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138476)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28979, by decide⟩ ⟨28980, by decide⟩ ⟨28981, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138476) = [(28979, 2), (28980, 2), (28981, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum362 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum363 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum364 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum362 (mem144 Elkies28.K28Q028.datum362 hm0) ⟨28979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum363 (mem144 Elkies28.K28Q028.datum363 hm1) ⟨28980, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum364 (mem144 Elkies28.K28Q028.datum364 hm2) ⟨28981, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138476

namespace Row138477
local instance : Fact (Nat.Prime 337681) := ⟨Elkies28.K28Q028.datum365.prime⟩
noncomputable def split : SplitData 337681 where
  t0 := Elkies28.K28Q028.datum365.translatedRoot
  t1 := Elkies28.K28Q028.datum366.translatedRoot
  t2 := Elkies28.K28Q028.datum367.translatedRoot
  exponent := Elkies28.K28Q028.datum365.exponent
  root0 := Elkies28.K28Q028.datum365.root
  root1 := Elkies28.K28Q028.datum366.root
  root2 := Elkies28.K28Q028.datum367.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138477)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28982, by decide⟩ ⟨28983, by decide⟩ ⟨28984, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138477) = [(28982, 2), (28983, 2), (28984, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum365 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum366 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum367 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum365 (mem144 Elkies28.K28Q028.datum365 hm0) ⟨28982, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum366 (mem144 Elkies28.K28Q028.datum366 hm1) ⟨28983, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum367 (mem144 Elkies28.K28Q028.datum367 hm2) ⟨28984, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138477

namespace Row138478
local instance : Fact (Nat.Prime 337691) := ⟨Elkies28.K28Q028.datum368.prime⟩
noncomputable def split : SplitData 337691 where
  t0 := Elkies28.K28Q028.datum368.translatedRoot
  t1 := Elkies28.K28Q028.datum369.translatedRoot
  t2 := Elkies28.K28Q028.datum370.translatedRoot
  exponent := Elkies28.K28Q028.datum368.exponent
  root0 := Elkies28.K28Q028.datum368.root
  root1 := Elkies28.K28Q028.datum369.root
  root2 := Elkies28.K28Q028.datum370.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138478)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28985, by decide⟩ ⟨28986, by decide⟩ ⟨28987, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138478) = [(28985, 2), (28986, 2), (28987, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum368 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum369 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum370 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum368 (mem144 Elkies28.K28Q028.datum368 hm0) ⟨28985, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum369 (mem144 Elkies28.K28Q028.datum369 hm1) ⟨28986, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum370 (mem144 Elkies28.K28Q028.datum370 hm2) ⟨28987, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138478

namespace Row138479
local instance : Fact (Nat.Prime 337817) := ⟨Elkies28.K28Q028.datum376.prime⟩
noncomputable def split : SplitData 337817 where
  t0 := Elkies28.K28Q028.datum376.translatedRoot
  t1 := Elkies28.K28Q028.datum377.translatedRoot
  t2 := Elkies28.K28Q028.datum378.translatedRoot
  exponent := Elkies28.K28Q028.datum376.exponent
  root0 := Elkies28.K28Q028.datum376.root
  root1 := Elkies28.K28Q028.datum377.root
  root2 := Elkies28.K28Q028.datum378.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138479)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28993, by decide⟩ ⟨28994, by decide⟩ ⟨28995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138479) = [(28993, 2), (28994, 2), (28995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum376 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum377 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum378 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum376 (mem144 Elkies28.K28Q028.datum376 hm0) ⟨28993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum377 (mem144 Elkies28.K28Q028.datum377 hm1) ⟨28994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum378 (mem144 Elkies28.K28Q028.datum378 hm2) ⟨28995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138479

namespace Row138480
local instance : Fact (Nat.Prime 337853) := ⟨Elkies28.K28Q028.datum379.prime⟩
noncomputable def split : SplitData 337853 where
  t0 := Elkies28.K28Q028.datum379.translatedRoot
  t1 := Elkies28.K28Q028.datum380.translatedRoot
  t2 := Elkies28.K28Q028.datum381.translatedRoot
  exponent := Elkies28.K28Q028.datum379.exponent
  root0 := Elkies28.K28Q028.datum379.root
  root1 := Elkies28.K28Q028.datum380.root
  root2 := Elkies28.K28Q028.datum381.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138480)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨28996, by decide⟩ ⟨28997, by decide⟩ ⟨28998, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138480) = [(28996, 2), (28997, 2), (28998, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum379 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum380 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum381 ∈ Elkies28.K28C144.rawData := by simp [Elkies28.K28C144.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum379 (mem144 Elkies28.K28Q028.datum379 hm0) ⟨28996, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum380 (mem144 Elkies28.K28Q028.datum380 hm1) ⟨28997, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum381 (mem144 Elkies28.K28Q028.datum381 hm2) ⟨28998, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138480

namespace Row138481
local instance : Fact (Nat.Prime 337873) := ⟨Elkies28.K28Q028.datum383.prime⟩
noncomputable def split : SplitData 337873 where
  t0 := Elkies28.K28Q028.datum383.translatedRoot
  t1 := Elkies28.K28Q028.datum384.translatedRoot
  t2 := Elkies28.K28Q028.datum385.translatedRoot
  exponent := Elkies28.K28Q028.datum383.exponent
  root0 := Elkies28.K28Q028.datum383.root
  root1 := Elkies28.K28Q028.datum384.root
  root2 := Elkies28.K28Q028.datum385.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138481)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29000, by decide⟩ ⟨29001, by decide⟩ ⟨29002, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138481) = [(29000, 2), (29001, 2), (29002, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum383 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum384 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum385 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum383 (mem145 Elkies28.K28Q028.datum383 hm0) ⟨29000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum384 (mem145 Elkies28.K28Q028.datum384 hm1) ⟨29001, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum385 (mem145 Elkies28.K28Q028.datum385 hm2) ⟨29002, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138481

namespace Row138482
local instance : Fact (Nat.Prime 337969) := ⟨Elkies28.K28Q028.datum389.prime⟩
noncomputable def split : SplitData 337969 where
  t0 := Elkies28.K28Q028.datum389.translatedRoot
  t1 := Elkies28.K28Q028.datum390.translatedRoot
  t2 := Elkies28.K28Q028.datum391.translatedRoot
  exponent := Elkies28.K28Q028.datum389.exponent
  root0 := Elkies28.K28Q028.datum389.root
  root1 := Elkies28.K28Q028.datum390.root
  root2 := Elkies28.K28Q028.datum391.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138482)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29006, by decide⟩ ⟨29007, by decide⟩ ⟨29008, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138482) = [(29006, 2), (29007, 2), (29008, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum389 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum390 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum391 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum389 (mem145 Elkies28.K28Q028.datum389 hm0) ⟨29006, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum390 (mem145 Elkies28.K28Q028.datum390 hm1) ⟨29007, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum391 (mem145 Elkies28.K28Q028.datum391 hm2) ⟨29008, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138482

namespace Row138483
local instance : Fact (Nat.Prime 338153) := ⟨Elkies28.K28Q028.datum398.prime⟩
noncomputable def split : SplitData 338153 where
  t0 := Elkies28.K28Q028.datum398.translatedRoot
  t1 := Elkies28.K28Q028.datum399.translatedRoot
  t2 := Elkies28.K28Q029.datum000.translatedRoot
  exponent := Elkies28.K28Q028.datum398.exponent
  root0 := Elkies28.K28Q028.datum398.root
  root1 := Elkies28.K28Q028.datum399.root
  root2 := Elkies28.K28Q029.datum000.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138483)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29015, by decide⟩ ⟨29016, by decide⟩ ⟨29017, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138483) = [(29015, 2), (29016, 2), (29017, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum398 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q028.datum399 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum000 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q028.datum398 (mem145 Elkies28.K28Q028.datum398 hm0) ⟨29015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q028.datum399 (mem145 Elkies28.K28Q028.datum399 hm1) ⟨29016, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum000 (mem145 Elkies28.K28Q029.datum000 hm2) ⟨29017, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138483

namespace Row138484
local instance : Fact (Nat.Prime 338167) := ⟨Elkies28.K28Q029.datum002.prime⟩
noncomputable def split : SplitData 338167 where
  t0 := Elkies28.K28Q029.datum002.translatedRoot
  t1 := Elkies28.K28Q029.datum003.translatedRoot
  t2 := Elkies28.K28Q029.datum004.translatedRoot
  exponent := Elkies28.K28Q029.datum002.exponent
  root0 := Elkies28.K28Q029.datum002.root
  root1 := Elkies28.K28Q029.datum003.root
  root2 := Elkies28.K28Q029.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138484)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29019, by decide⟩ ⟨29020, by decide⟩ ⟨29021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138484) = [(29019, 2), (29020, 2), (29021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum002 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum003 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum004 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum002 (mem145 Elkies28.K28Q029.datum002 hm0) ⟨29019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum003 (mem145 Elkies28.K28Q029.datum003 hm1) ⟨29020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum004 (mem145 Elkies28.K28Q029.datum004 hm2) ⟨29021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138484

namespace Row138485
local instance : Fact (Nat.Prime 338203) := ⟨Elkies28.K28Q029.datum007.prime⟩
noncomputable def split : SplitData 338203 where
  t0 := Elkies28.K28Q029.datum007.translatedRoot
  t1 := Elkies28.K28Q029.datum008.translatedRoot
  t2 := Elkies28.K28Q029.datum009.translatedRoot
  exponent := Elkies28.K28Q029.datum007.exponent
  root0 := Elkies28.K28Q029.datum007.root
  root1 := Elkies28.K28Q029.datum008.root
  root2 := Elkies28.K28Q029.datum009.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138485)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29024, by decide⟩ ⟨29025, by decide⟩ ⟨29026, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138485) = [(29024, 2), (29025, 2), (29026, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum007 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum008 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum009 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum007 (mem145 Elkies28.K28Q029.datum007 hm0) ⟨29024, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum008 (mem145 Elkies28.K28Q029.datum008 hm1) ⟨29025, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum009 (mem145 Elkies28.K28Q029.datum009 hm2) ⟨29026, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138485

namespace Row138486
local instance : Fact (Nat.Prime 338231) := ⟨Elkies28.K28Q029.datum012.prime⟩
noncomputable def split : SplitData 338231 where
  t0 := Elkies28.K28Q029.datum012.translatedRoot
  t1 := Elkies28.K28Q029.datum013.translatedRoot
  t2 := Elkies28.K28Q029.datum014.translatedRoot
  exponent := Elkies28.K28Q029.datum012.exponent
  root0 := Elkies28.K28Q029.datum012.root
  root1 := Elkies28.K28Q029.datum013.root
  root2 := Elkies28.K28Q029.datum014.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138486)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29029, by decide⟩ ⟨29030, by decide⟩ ⟨29031, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138486) = [(29029, 2), (29030, 2), (29031, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum012 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum013 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum014 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum012 (mem145 Elkies28.K28Q029.datum012 hm0) ⟨29029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum013 (mem145 Elkies28.K28Q029.datum013 hm1) ⟨29030, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum014 (mem145 Elkies28.K28Q029.datum014 hm2) ⟨29031, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138486

namespace Row138487
local instance : Fact (Nat.Prime 338237) := ⟨Elkies28.K28Q029.datum015.prime⟩
noncomputable def split : SplitData 338237 where
  t0 := Elkies28.K28Q029.datum015.translatedRoot
  t1 := Elkies28.K28Q029.datum016.translatedRoot
  t2 := Elkies28.K28Q029.datum017.translatedRoot
  exponent := Elkies28.K28Q029.datum015.exponent
  root0 := Elkies28.K28Q029.datum015.root
  root1 := Elkies28.K28Q029.datum016.root
  root2 := Elkies28.K28Q029.datum017.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138487)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29032, by decide⟩ ⟨29033, by decide⟩ ⟨29034, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138487) = [(29032, 2), (29033, 2), (29034, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum015 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum016 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum017 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum015 (mem145 Elkies28.K28Q029.datum015 hm0) ⟨29032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum016 (mem145 Elkies28.K28Q029.datum016 hm1) ⟨29033, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum017 (mem145 Elkies28.K28Q029.datum017 hm2) ⟨29034, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138487

namespace Row138488
local instance : Fact (Nat.Prime 338321) := ⟨Elkies28.K28Q029.datum024.prime⟩
noncomputable def split : SplitData 338321 where
  t0 := Elkies28.K28Q029.datum024.translatedRoot
  t1 := Elkies28.K28Q029.datum025.translatedRoot
  t2 := Elkies28.K28Q029.datum026.translatedRoot
  exponent := Elkies28.K28Q029.datum024.exponent
  root0 := Elkies28.K28Q029.datum024.root
  root1 := Elkies28.K28Q029.datum025.root
  root2 := Elkies28.K28Q029.datum026.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138488)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29041, by decide⟩ ⟨29042, by decide⟩ ⟨29043, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138488) = [(29041, 2), (29042, 2), (29043, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum024 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum025 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum026 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum024 (mem145 Elkies28.K28Q029.datum024 hm0) ⟨29041, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum025 (mem145 Elkies28.K28Q029.datum025 hm1) ⟨29042, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum026 (mem145 Elkies28.K28Q029.datum026 hm2) ⟨29043, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138488

namespace Row138489
local instance : Fact (Nat.Prime 338413) := ⟨Elkies28.K28Q029.datum031.prime⟩
noncomputable def split : SplitData 338413 where
  t0 := Elkies28.K28Q029.datum031.translatedRoot
  t1 := Elkies28.K28Q029.datum032.translatedRoot
  t2 := Elkies28.K28Q029.datum033.translatedRoot
  exponent := Elkies28.K28Q029.datum031.exponent
  root0 := Elkies28.K28Q029.datum031.root
  root1 := Elkies28.K28Q029.datum032.root
  root2 := Elkies28.K28Q029.datum033.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138489)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29048, by decide⟩ ⟨29049, by decide⟩ ⟨29050, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138489) = [(29048, 2), (29049, 2), (29050, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum031 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum032 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum033 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum031 (mem145 Elkies28.K28Q029.datum031 hm0) ⟨29048, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum032 (mem145 Elkies28.K28Q029.datum032 hm1) ⟨29049, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum033 (mem145 Elkies28.K28Q029.datum033 hm2) ⟨29050, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138489

namespace Row138490
local instance : Fact (Nat.Prime 338449) := ⟨Elkies28.K28Q029.datum036.prime⟩
noncomputable def split : SplitData 338449 where
  t0 := Elkies28.K28Q029.datum036.translatedRoot
  t1 := Elkies28.K28Q029.datum037.translatedRoot
  t2 := Elkies28.K28Q029.datum038.translatedRoot
  exponent := Elkies28.K28Q029.datum036.exponent
  root0 := Elkies28.K28Q029.datum036.root
  root1 := Elkies28.K28Q029.datum037.root
  root2 := Elkies28.K28Q029.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138490)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29053, by decide⟩ ⟨29054, by decide⟩ ⟨29055, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138490) = [(29053, 2), (29054, 2), (29055, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum036 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum037 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum038 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum036 (mem145 Elkies28.K28Q029.datum036 hm0) ⟨29053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum037 (mem145 Elkies28.K28Q029.datum037 hm1) ⟨29054, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum038 (mem145 Elkies28.K28Q029.datum038 hm2) ⟨29055, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138490

namespace Row138491
local instance : Fact (Nat.Prime 338461) := ⟨Elkies28.K28Q029.datum039.prime⟩
noncomputable def split : SplitData 338461 where
  t0 := Elkies28.K28Q029.datum039.translatedRoot
  t1 := Elkies28.K28Q029.datum040.translatedRoot
  t2 := Elkies28.K28Q029.datum041.translatedRoot
  exponent := Elkies28.K28Q029.datum039.exponent
  root0 := Elkies28.K28Q029.datum039.root
  root1 := Elkies28.K28Q029.datum040.root
  root2 := Elkies28.K28Q029.datum041.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138491)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29056, by decide⟩ ⟨29057, by decide⟩ ⟨29058, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138491) = [(29056, 2), (29057, 2), (29058, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum039 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum040 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum041 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum039 (mem145 Elkies28.K28Q029.datum039 hm0) ⟨29056, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum040 (mem145 Elkies28.K28Q029.datum040 hm1) ⟨29057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum041 (mem145 Elkies28.K28Q029.datum041 hm2) ⟨29058, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138491

namespace Row138492
local instance : Fact (Nat.Prime 338473) := ⟨Elkies28.K28Q029.datum042.prime⟩
noncomputable def split : SplitData 338473 where
  t0 := Elkies28.K28Q029.datum042.translatedRoot
  t1 := Elkies28.K28Q029.datum043.translatedRoot
  t2 := Elkies28.K28Q029.datum044.translatedRoot
  exponent := Elkies28.K28Q029.datum042.exponent
  root0 := Elkies28.K28Q029.datum042.root
  root1 := Elkies28.K28Q029.datum043.root
  root2 := Elkies28.K28Q029.datum044.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138492)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29059, by decide⟩ ⟨29060, by decide⟩ ⟨29061, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138492) = [(29059, 2), (29060, 2), (29061, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum042 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum043 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum044 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum042 (mem145 Elkies28.K28Q029.datum042 hm0) ⟨29059, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum043 (mem145 Elkies28.K28Q029.datum043 hm1) ⟨29060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum044 (mem145 Elkies28.K28Q029.datum044 hm2) ⟨29061, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138492

namespace Row138493
local instance : Fact (Nat.Prime 338477) := ⟨Elkies28.K28Q029.datum045.prime⟩
noncomputable def split : SplitData 338477 where
  t0 := Elkies28.K28Q029.datum045.translatedRoot
  t1 := Elkies28.K28Q029.datum046.translatedRoot
  t2 := Elkies28.K28Q029.datum047.translatedRoot
  exponent := Elkies28.K28Q029.datum045.exponent
  root0 := Elkies28.K28Q029.datum045.root
  root1 := Elkies28.K28Q029.datum046.root
  root2 := Elkies28.K28Q029.datum047.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138493)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29062, by decide⟩ ⟨29063, by decide⟩ ⟨29064, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138493) = [(29062, 2), (29063, 2), (29064, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum045 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum046 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum047 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum045 (mem145 Elkies28.K28Q029.datum045 hm0) ⟨29062, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum046 (mem145 Elkies28.K28Q029.datum046 hm1) ⟨29063, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum047 (mem145 Elkies28.K28Q029.datum047 hm2) ⟨29064, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138493

namespace Row138494
local instance : Fact (Nat.Prime 338707) := ⟨Elkies28.K28Q029.datum058.prime⟩
noncomputable def split : SplitData 338707 where
  t0 := Elkies28.K28Q029.datum058.translatedRoot
  t1 := Elkies28.K28Q029.datum059.translatedRoot
  t2 := Elkies28.K28Q029.datum060.translatedRoot
  exponent := Elkies28.K28Q029.datum058.exponent
  root0 := Elkies28.K28Q029.datum058.root
  root1 := Elkies28.K28Q029.datum059.root
  root2 := Elkies28.K28Q029.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138494)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29075, by decide⟩ ⟨29076, by decide⟩ ⟨29077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138494) = [(29075, 2), (29076, 2), (29077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum058 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum059 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum060 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum058 (mem145 Elkies28.K28Q029.datum058 hm0) ⟨29075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum059 (mem145 Elkies28.K28Q029.datum059 hm1) ⟨29076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum060 (mem145 Elkies28.K28Q029.datum060 hm2) ⟨29077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138494

namespace Row138495
local instance : Fact (Nat.Prime 338761) := ⟨Elkies28.K28Q029.datum062.prime⟩
noncomputable def split : SplitData 338761 where
  t0 := Elkies28.K28Q029.datum062.translatedRoot
  t1 := Elkies28.K28Q029.datum063.translatedRoot
  t2 := Elkies28.K28Q029.datum064.translatedRoot
  exponent := Elkies28.K28Q029.datum062.exponent
  root0 := Elkies28.K28Q029.datum062.root
  root1 := Elkies28.K28Q029.datum063.root
  root2 := Elkies28.K28Q029.datum064.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138495)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29079, by decide⟩ ⟨29080, by decide⟩ ⟨29081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138495) = [(29079, 2), (29080, 2), (29081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum062 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum063 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum064 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum062 (mem145 Elkies28.K28Q029.datum062 hm0) ⟨29079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum063 (mem145 Elkies28.K28Q029.datum063 hm1) ⟨29080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum064 (mem145 Elkies28.K28Q029.datum064 hm2) ⟨29081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138495

namespace Row138496
local instance : Fact (Nat.Prime 338791) := ⟨Elkies28.K28Q029.datum066.prime⟩
noncomputable def split : SplitData 338791 where
  t0 := Elkies28.K28Q029.datum066.translatedRoot
  t1 := Elkies28.K28Q029.datum067.translatedRoot
  t2 := Elkies28.K28Q029.datum068.translatedRoot
  exponent := Elkies28.K28Q029.datum066.exponent
  root0 := Elkies28.K28Q029.datum066.root
  root1 := Elkies28.K28Q029.datum067.root
  root2 := Elkies28.K28Q029.datum068.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138496)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29083, by decide⟩ ⟨29084, by decide⟩ ⟨29085, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138496) = [(29083, 2), (29084, 2), (29085, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum066 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum067 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum068 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum066 (mem145 Elkies28.K28Q029.datum066 hm0) ⟨29083, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum067 (mem145 Elkies28.K28Q029.datum067 hm1) ⟨29084, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum068 (mem145 Elkies28.K28Q029.datum068 hm2) ⟨29085, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138496

namespace Row138497
local instance : Fact (Nat.Prime 338851) := ⟨Elkies28.K28Q029.datum071.prime⟩
noncomputable def split : SplitData 338851 where
  t0 := Elkies28.K28Q029.datum071.translatedRoot
  t1 := Elkies28.K28Q029.datum072.translatedRoot
  t2 := Elkies28.K28Q029.datum073.translatedRoot
  exponent := Elkies28.K28Q029.datum071.exponent
  root0 := Elkies28.K28Q029.datum071.root
  root1 := Elkies28.K28Q029.datum072.root
  root2 := Elkies28.K28Q029.datum073.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138497)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29088, by decide⟩ ⟨29089, by decide⟩ ⟨29090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138497) = [(29088, 2), (29089, 2), (29090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum071 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum072 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum073 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum071 (mem145 Elkies28.K28Q029.datum071 hm0) ⟨29088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum072 (mem145 Elkies28.K28Q029.datum072 hm1) ⟨29089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum073 (mem145 Elkies28.K28Q029.datum073 hm2) ⟨29090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138497

namespace Row138498
local instance : Fact (Nat.Prime 338857) := ⟨Elkies28.K28Q029.datum074.prime⟩
noncomputable def split : SplitData 338857 where
  t0 := Elkies28.K28Q029.datum074.translatedRoot
  t1 := Elkies28.K28Q029.datum075.translatedRoot
  t2 := Elkies28.K28Q029.datum076.translatedRoot
  exponent := Elkies28.K28Q029.datum074.exponent
  root0 := Elkies28.K28Q029.datum074.root
  root1 := Elkies28.K28Q029.datum075.root
  root2 := Elkies28.K28Q029.datum076.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138498)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29091, by decide⟩ ⟨29092, by decide⟩ ⟨29093, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138498) = [(29091, 2), (29092, 2), (29093, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum074 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum075 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum076 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum074 (mem145 Elkies28.K28Q029.datum074 hm0) ⟨29091, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum075 (mem145 Elkies28.K28Q029.datum075 hm1) ⟨29092, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum076 (mem145 Elkies28.K28Q029.datum076 hm2) ⟨29093, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138498

namespace Row138499
local instance : Fact (Nat.Prime 339023) := ⟨Elkies28.K28Q029.datum080.prime⟩
noncomputable def split : SplitData 339023 where
  t0 := Elkies28.K28Q029.datum080.translatedRoot
  t1 := Elkies28.K28Q029.datum081.translatedRoot
  t2 := Elkies28.K28Q029.datum082.translatedRoot
  exponent := Elkies28.K28Q029.datum080.exponent
  root0 := Elkies28.K28Q029.datum080.root
  root1 := Elkies28.K28Q029.datum081.root
  root2 := Elkies28.K28Q029.datum082.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138499)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29097, by decide⟩ ⟨29098, by decide⟩ ⟨29099, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138499) = [(29097, 2), (29098, 2), (29099, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum080 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum081 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum082 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum080 (mem145 Elkies28.K28Q029.datum080 hm0) ⟨29097, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum081 (mem145 Elkies28.K28Q029.datum081 hm1) ⟨29098, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum082 (mem145 Elkies28.K28Q029.datum082 hm2) ⟨29099, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138499

namespace Row138500
local instance : Fact (Nat.Prime 339103) := ⟨Elkies28.K28Q029.datum085.prime⟩
noncomputable def split : SplitData 339103 where
  t0 := Elkies28.K28Q029.datum085.translatedRoot
  t1 := Elkies28.K28Q029.datum086.translatedRoot
  t2 := Elkies28.K28Q029.datum087.translatedRoot
  exponent := Elkies28.K28Q029.datum085.exponent
  root0 := Elkies28.K28Q029.datum085.root
  root1 := Elkies28.K28Q029.datum086.root
  root2 := Elkies28.K28Q029.datum087.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138500)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29102, by decide⟩ ⟨29103, by decide⟩ ⟨29104, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138500) = [(29102, 2), (29103, 2), (29104, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum085 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum086 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum087 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum085 (mem145 Elkies28.K28Q029.datum085 hm0) ⟨29102, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum086 (mem145 Elkies28.K28Q029.datum086 hm1) ⟨29103, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum087 (mem145 Elkies28.K28Q029.datum087 hm2) ⟨29104, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138500

namespace Row138501
local instance : Fact (Nat.Prime 339211) := ⟨Elkies28.K28Q029.datum094.prime⟩
noncomputable def split : SplitData 339211 where
  t0 := Elkies28.K28Q029.datum094.translatedRoot
  t1 := Elkies28.K28Q029.datum095.translatedRoot
  t2 := Elkies28.K28Q029.datum096.translatedRoot
  exponent := Elkies28.K28Q029.datum094.exponent
  root0 := Elkies28.K28Q029.datum094.root
  root1 := Elkies28.K28Q029.datum095.root
  root2 := Elkies28.K28Q029.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138501)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29111, by decide⟩ ⟨29112, by decide⟩ ⟨29113, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138501) = [(29111, 2), (29112, 2), (29113, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum094 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum095 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum096 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum094 (mem145 Elkies28.K28Q029.datum094 hm0) ⟨29111, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum095 (mem145 Elkies28.K28Q029.datum095 hm1) ⟨29112, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum096 (mem145 Elkies28.K28Q029.datum096 hm2) ⟨29113, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138501

namespace Row138502
local instance : Fact (Nat.Prime 339223) := ⟨Elkies28.K28Q029.datum097.prime⟩
noncomputable def split : SplitData 339223 where
  t0 := Elkies28.K28Q029.datum097.translatedRoot
  t1 := Elkies28.K28Q029.datum098.translatedRoot
  t2 := Elkies28.K28Q029.datum099.translatedRoot
  exponent := Elkies28.K28Q029.datum097.exponent
  root0 := Elkies28.K28Q029.datum097.root
  root1 := Elkies28.K28Q029.datum098.root
  root2 := Elkies28.K28Q029.datum099.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138502)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29114, by decide⟩ ⟨29115, by decide⟩ ⟨29116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138502) = [(29114, 2), (29115, 2), (29116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum097 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum098 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum099 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum097 (mem145 Elkies28.K28Q029.datum097 hm0) ⟨29114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum098 (mem145 Elkies28.K28Q029.datum098 hm1) ⟨29115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum099 (mem145 Elkies28.K28Q029.datum099 hm2) ⟨29116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138502

namespace Row138503
local instance : Fact (Nat.Prime 339341) := ⟨Elkies28.K28Q029.datum106.prime⟩
noncomputable def split : SplitData 339341 where
  t0 := Elkies28.K28Q029.datum106.translatedRoot
  t1 := Elkies28.K28Q029.datum107.translatedRoot
  t2 := Elkies28.K28Q029.datum108.translatedRoot
  exponent := Elkies28.K28Q029.datum106.exponent
  root0 := Elkies28.K28Q029.datum106.root
  root1 := Elkies28.K28Q029.datum107.root
  root2 := Elkies28.K28Q029.datum108.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138503)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29123, by decide⟩ ⟨29124, by decide⟩ ⟨29125, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138503) = [(29123, 2), (29124, 2), (29125, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum106 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum107 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum108 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum106 (mem145 Elkies28.K28Q029.datum106 hm0) ⟨29123, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum107 (mem145 Elkies28.K28Q029.datum107 hm1) ⟨29124, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum108 (mem145 Elkies28.K28Q029.datum108 hm2) ⟨29125, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138503

namespace Row138504
local instance : Fact (Nat.Prime 339433) := ⟨Elkies28.K28Q029.datum110.prime⟩
noncomputable def split : SplitData 339433 where
  t0 := Elkies28.K28Q029.datum110.translatedRoot
  t1 := Elkies28.K28Q029.datum111.translatedRoot
  t2 := Elkies28.K28Q029.datum112.translatedRoot
  exponent := Elkies28.K28Q029.datum110.exponent
  root0 := Elkies28.K28Q029.datum110.root
  root1 := Elkies28.K28Q029.datum111.root
  root2 := Elkies28.K28Q029.datum112.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138504)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29127, by decide⟩ ⟨29128, by decide⟩ ⟨29129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138504) = [(29127, 2), (29128, 2), (29129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum110 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum111 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum112 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum110 (mem145 Elkies28.K28Q029.datum110 hm0) ⟨29127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum111 (mem145 Elkies28.K28Q029.datum111 hm1) ⟨29128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum112 (mem145 Elkies28.K28Q029.datum112 hm2) ⟨29129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138504

namespace Row138505
local instance : Fact (Nat.Prime 339649) := ⟨Elkies28.K28Q029.datum120.prime⟩
noncomputable def split : SplitData 339649 where
  t0 := Elkies28.K28Q029.datum120.translatedRoot
  t1 := Elkies28.K28Q029.datum121.translatedRoot
  t2 := Elkies28.K28Q029.datum122.translatedRoot
  exponent := Elkies28.K28Q029.datum120.exponent
  root0 := Elkies28.K28Q029.datum120.root
  root1 := Elkies28.K28Q029.datum121.root
  root2 := Elkies28.K28Q029.datum122.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138505)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29137, by decide⟩ ⟨29138, by decide⟩ ⟨29139, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138505) = [(29137, 2), (29138, 2), (29139, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum120 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum121 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum122 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum120 (mem145 Elkies28.K28Q029.datum120 hm0) ⟨29137, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum121 (mem145 Elkies28.K28Q029.datum121 hm1) ⟨29138, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum122 (mem145 Elkies28.K28Q029.datum122 hm2) ⟨29139, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138505

namespace Row138506
local instance : Fact (Nat.Prime 339749) := ⟨Elkies28.K28Q029.datum127.prime⟩
noncomputable def split : SplitData 339749 where
  t0 := Elkies28.K28Q029.datum127.translatedRoot
  t1 := Elkies28.K28Q029.datum128.translatedRoot
  t2 := Elkies28.K28Q029.datum129.translatedRoot
  exponent := Elkies28.K28Q029.datum127.exponent
  root0 := Elkies28.K28Q029.datum127.root
  root1 := Elkies28.K28Q029.datum128.root
  root2 := Elkies28.K28Q029.datum129.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138506)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29144, by decide⟩ ⟨29145, by decide⟩ ⟨29146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138506) = [(29144, 2), (29145, 2), (29146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum127 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum128 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum129 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum127 (mem145 Elkies28.K28Q029.datum127 hm0) ⟨29144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum128 (mem145 Elkies28.K28Q029.datum128 hm1) ⟨29145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum129 (mem145 Elkies28.K28Q029.datum129 hm2) ⟨29146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138506

namespace Row138507
local instance : Fact (Nat.Prime 339817) := ⟨Elkies28.K28Q029.datum135.prime⟩
noncomputable def split : SplitData 339817 where
  t0 := Elkies28.K28Q029.datum135.translatedRoot
  t1 := Elkies28.K28Q029.datum136.translatedRoot
  t2 := Elkies28.K28Q029.datum137.translatedRoot
  exponent := Elkies28.K28Q029.datum135.exponent
  root0 := Elkies28.K28Q029.datum135.root
  root1 := Elkies28.K28Q029.datum136.root
  root2 := Elkies28.K28Q029.datum137.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138507)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29152, by decide⟩ ⟨29153, by decide⟩ ⟨29154, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138507) = [(29152, 2), (29153, 2), (29154, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum135 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum136 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum137 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum135 (mem145 Elkies28.K28Q029.datum135 hm0) ⟨29152, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum136 (mem145 Elkies28.K28Q029.datum136 hm1) ⟨29153, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum137 (mem145 Elkies28.K28Q029.datum137 hm2) ⟨29154, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138507

namespace Row138508
local instance : Fact (Nat.Prime 339827) := ⟨Elkies28.K28Q029.datum139.prime⟩
noncomputable def split : SplitData 339827 where
  t0 := Elkies28.K28Q029.datum139.translatedRoot
  t1 := Elkies28.K28Q029.datum140.translatedRoot
  t2 := Elkies28.K28Q029.datum141.translatedRoot
  exponent := Elkies28.K28Q029.datum139.exponent
  root0 := Elkies28.K28Q029.datum139.root
  root1 := Elkies28.K28Q029.datum140.root
  root2 := Elkies28.K28Q029.datum141.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138508)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29156, by decide⟩ ⟨29157, by decide⟩ ⟨29158, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138508) = [(29156, 2), (29157, 2), (29158, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum139 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum140 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum141 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum139 (mem145 Elkies28.K28Q029.datum139 hm0) ⟨29156, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum140 (mem145 Elkies28.K28Q029.datum140 hm1) ⟨29157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum141 (mem145 Elkies28.K28Q029.datum141 hm2) ⟨29158, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138508

namespace Row138509
local instance : Fact (Nat.Prime 339887) := ⟨Elkies28.K28Q029.datum144.prime⟩
noncomputable def split : SplitData 339887 where
  t0 := Elkies28.K28Q029.datum144.translatedRoot
  t1 := Elkies28.K28Q029.datum145.translatedRoot
  t2 := Elkies28.K28Q029.datum146.translatedRoot
  exponent := Elkies28.K28Q029.datum144.exponent
  root0 := Elkies28.K28Q029.datum144.root
  root1 := Elkies28.K28Q029.datum145.root
  root2 := Elkies28.K28Q029.datum146.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138509)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29161, by decide⟩ ⟨29162, by decide⟩ ⟨29163, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138509) = [(29161, 2), (29162, 2), (29163, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum144 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum145 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum146 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum144 (mem145 Elkies28.K28Q029.datum144 hm0) ⟨29161, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum145 (mem145 Elkies28.K28Q029.datum145 hm1) ⟨29162, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum146 (mem145 Elkies28.K28Q029.datum146 hm2) ⟨29163, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138509

namespace Row138510
local instance : Fact (Nat.Prime 339907) := ⟨Elkies28.K28Q029.datum147.prime⟩
noncomputable def split : SplitData 339907 where
  t0 := Elkies28.K28Q029.datum147.translatedRoot
  t1 := Elkies28.K28Q029.datum148.translatedRoot
  t2 := Elkies28.K28Q029.datum149.translatedRoot
  exponent := Elkies28.K28Q029.datum147.exponent
  root0 := Elkies28.K28Q029.datum147.root
  root1 := Elkies28.K28Q029.datum148.root
  root2 := Elkies28.K28Q029.datum149.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138510)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29164, by decide⟩ ⟨29165, by decide⟩ ⟨29166, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138510) = [(29164, 2), (29165, 2), (29166, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum147 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum148 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum149 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum147 (mem145 Elkies28.K28Q029.datum147 hm0) ⟨29164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum148 (mem145 Elkies28.K28Q029.datum148 hm1) ⟨29165, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum149 (mem145 Elkies28.K28Q029.datum149 hm2) ⟨29166, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138510

namespace Row138511
local instance : Fact (Nat.Prime 339991) := ⟨Elkies28.K28Q029.datum151.prime⟩
noncomputable def split : SplitData 339991 where
  t0 := Elkies28.K28Q029.datum151.translatedRoot
  t1 := Elkies28.K28Q029.datum152.translatedRoot
  t2 := Elkies28.K28Q029.datum153.translatedRoot
  exponent := Elkies28.K28Q029.datum151.exponent
  root0 := Elkies28.K28Q029.datum151.root
  root1 := Elkies28.K28Q029.datum152.root
  root2 := Elkies28.K28Q029.datum153.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138511)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29168, by decide⟩ ⟨29169, by decide⟩ ⟨29170, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138511) = [(29168, 2), (29169, 2), (29170, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum151 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum152 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum153 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum151 (mem145 Elkies28.K28Q029.datum151 hm0) ⟨29168, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum152 (mem145 Elkies28.K28Q029.datum152 hm1) ⟨29169, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum153 (mem145 Elkies28.K28Q029.datum153 hm2) ⟨29170, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138511

namespace Row138512
local instance : Fact (Nat.Prime 340031) := ⟨Elkies28.K28Q029.datum155.prime⟩
noncomputable def split : SplitData 340031 where
  t0 := Elkies28.K28Q029.datum155.translatedRoot
  t1 := Elkies28.K28Q029.datum156.translatedRoot
  t2 := Elkies28.K28Q029.datum157.translatedRoot
  exponent := Elkies28.K28Q029.datum155.exponent
  root0 := Elkies28.K28Q029.datum155.root
  root1 := Elkies28.K28Q029.datum156.root
  root2 := Elkies28.K28Q029.datum157.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138512)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29172, by decide⟩ ⟨29173, by decide⟩ ⟨29174, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138512) = [(29172, 2), (29173, 2), (29174, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum155 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum156 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum157 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum155 (mem145 Elkies28.K28Q029.datum155 hm0) ⟨29172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum156 (mem145 Elkies28.K28Q029.datum156 hm1) ⟨29173, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum157 (mem145 Elkies28.K28Q029.datum157 hm2) ⟨29174, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138512

namespace Row138513
local instance : Fact (Nat.Prime 340267) := ⟨Elkies28.K28Q029.datum167.prime⟩
noncomputable def split : SplitData 340267 where
  t0 := Elkies28.K28Q029.datum167.translatedRoot
  t1 := Elkies28.K28Q029.datum168.translatedRoot
  t2 := Elkies28.K28Q029.datum169.translatedRoot
  exponent := Elkies28.K28Q029.datum167.exponent
  root0 := Elkies28.K28Q029.datum167.root
  root1 := Elkies28.K28Q029.datum168.root
  root2 := Elkies28.K28Q029.datum169.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138513)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29184, by decide⟩ ⟨29185, by decide⟩ ⟨29186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138513) = [(29184, 2), (29185, 2), (29186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum167 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum168 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum169 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum167 (mem145 Elkies28.K28Q029.datum167 hm0) ⟨29184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum168 (mem145 Elkies28.K28Q029.datum168 hm1) ⟨29185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum169 (mem145 Elkies28.K28Q029.datum169 hm2) ⟨29186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138513

namespace Row138514
local instance : Fact (Nat.Prime 340381) := ⟨Elkies28.K28Q029.datum174.prime⟩
noncomputable def split : SplitData 340381 where
  t0 := Elkies28.K28Q029.datum174.translatedRoot
  t1 := Elkies28.K28Q029.datum175.translatedRoot
  t2 := Elkies28.K28Q029.datum176.translatedRoot
  exponent := Elkies28.K28Q029.datum174.exponent
  root0 := Elkies28.K28Q029.datum174.root
  root1 := Elkies28.K28Q029.datum175.root
  root2 := Elkies28.K28Q029.datum176.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138514)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29191, by decide⟩ ⟨29192, by decide⟩ ⟨29193, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138514) = [(29191, 2), (29192, 2), (29193, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum174 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum175 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum176 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum174 (mem145 Elkies28.K28Q029.datum174 hm0) ⟨29191, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum175 (mem145 Elkies28.K28Q029.datum175 hm1) ⟨29192, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum176 (mem145 Elkies28.K28Q029.datum176 hm2) ⟨29193, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138514

namespace Row138515
local instance : Fact (Nat.Prime 340447) := ⟨Elkies28.K28Q029.datum180.prime⟩
noncomputable def split : SplitData 340447 where
  t0 := Elkies28.K28Q029.datum180.translatedRoot
  t1 := Elkies28.K28Q029.datum181.translatedRoot
  t2 := Elkies28.K28Q029.datum182.translatedRoot
  exponent := Elkies28.K28Q029.datum180.exponent
  root0 := Elkies28.K28Q029.datum180.root
  root1 := Elkies28.K28Q029.datum181.root
  root2 := Elkies28.K28Q029.datum182.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138515)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29197, by decide⟩ ⟨29198, by decide⟩ ⟨29199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138515) = [(29197, 2), (29198, 2), (29199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum180 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum181 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum182 ∈ Elkies28.K28C145.rawData := by simp [Elkies28.K28C145.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum180 (mem145 Elkies28.K28Q029.datum180 hm0) ⟨29197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum181 (mem145 Elkies28.K28Q029.datum181 hm1) ⟨29198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum182 (mem145 Elkies28.K28Q029.datum182 hm2) ⟨29199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138515

namespace Row138516
local instance : Fact (Nat.Prime 340481) := ⟨Elkies28.K28Q029.datum184.prime⟩
noncomputable def split : SplitData 340481 where
  t0 := Elkies28.K28Q029.datum184.translatedRoot
  t1 := Elkies28.K28Q029.datum185.translatedRoot
  t2 := Elkies28.K28Q029.datum186.translatedRoot
  exponent := Elkies28.K28Q029.datum184.exponent
  root0 := Elkies28.K28Q029.datum184.root
  root1 := Elkies28.K28Q029.datum185.root
  root2 := Elkies28.K28Q029.datum186.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138516)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29201, by decide⟩ ⟨29202, by decide⟩ ⟨29203, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138516) = [(29201, 2), (29202, 2), (29203, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum184 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum185 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum186 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum184 (mem146 Elkies28.K28Q029.datum184 hm0) ⟨29201, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum185 (mem146 Elkies28.K28Q029.datum185 hm1) ⟨29202, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum186 (mem146 Elkies28.K28Q029.datum186 hm2) ⟨29203, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138516

namespace Row138517
local instance : Fact (Nat.Prime 340757) := ⟨Elkies28.K28Q029.datum197.prime⟩
noncomputable def split : SplitData 340757 where
  t0 := Elkies28.K28Q029.datum197.translatedRoot
  t1 := Elkies28.K28Q029.datum198.translatedRoot
  t2 := Elkies28.K28Q029.datum199.translatedRoot
  exponent := Elkies28.K28Q029.datum197.exponent
  root0 := Elkies28.K28Q029.datum197.root
  root1 := Elkies28.K28Q029.datum198.root
  root2 := Elkies28.K28Q029.datum199.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138517)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29214, by decide⟩ ⟨29215, by decide⟩ ⟨29216, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138517) = [(29214, 2), (29215, 2), (29216, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum197 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum198 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum199 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum197 (mem146 Elkies28.K28Q029.datum197 hm0) ⟨29214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum198 (mem146 Elkies28.K28Q029.datum198 hm1) ⟨29215, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum199 (mem146 Elkies28.K28Q029.datum199 hm2) ⟨29216, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138517

namespace Row138518
local instance : Fact (Nat.Prime 340793) := ⟨Elkies28.K28Q029.datum203.prime⟩
noncomputable def split : SplitData 340793 where
  t0 := Elkies28.K28Q029.datum203.translatedRoot
  t1 := Elkies28.K28Q029.datum204.translatedRoot
  t2 := Elkies28.K28Q029.datum205.translatedRoot
  exponent := Elkies28.K28Q029.datum203.exponent
  root0 := Elkies28.K28Q029.datum203.root
  root1 := Elkies28.K28Q029.datum204.root
  root2 := Elkies28.K28Q029.datum205.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138518)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29220, by decide⟩ ⟨29221, by decide⟩ ⟨29222, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138518) = [(29220, 2), (29221, 2), (29222, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum203 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum204 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum205 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum203 (mem146 Elkies28.K28Q029.datum203 hm0) ⟨29220, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum204 (mem146 Elkies28.K28Q029.datum204 hm1) ⟨29221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum205 (mem146 Elkies28.K28Q029.datum205 hm2) ⟨29222, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138518

namespace Row138519
local instance : Fact (Nat.Prime 340811) := ⟨Elkies28.K28Q029.datum206.prime⟩
noncomputable def split : SplitData 340811 where
  t0 := Elkies28.K28Q029.datum206.translatedRoot
  t1 := Elkies28.K28Q029.datum207.translatedRoot
  t2 := Elkies28.K28Q029.datum208.translatedRoot
  exponent := Elkies28.K28Q029.datum206.exponent
  root0 := Elkies28.K28Q029.datum206.root
  root1 := Elkies28.K28Q029.datum207.root
  root2 := Elkies28.K28Q029.datum208.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138519)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29223, by decide⟩ ⟨29224, by decide⟩ ⟨29225, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138519) = [(29223, 2), (29224, 2), (29225, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum206 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum207 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum208 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum206 (mem146 Elkies28.K28Q029.datum206 hm0) ⟨29223, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum207 (mem146 Elkies28.K28Q029.datum207 hm1) ⟨29224, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum208 (mem146 Elkies28.K28Q029.datum208 hm2) ⟨29225, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138519

namespace Row138520
local instance : Fact (Nat.Prime 340903) := ⟨Elkies28.K28Q029.datum212.prime⟩
noncomputable def split : SplitData 340903 where
  t0 := Elkies28.K28Q029.datum212.translatedRoot
  t1 := Elkies28.K28Q029.datum213.translatedRoot
  t2 := Elkies28.K28Q029.datum214.translatedRoot
  exponent := Elkies28.K28Q029.datum212.exponent
  root0 := Elkies28.K28Q029.datum212.root
  root1 := Elkies28.K28Q029.datum213.root
  root2 := Elkies28.K28Q029.datum214.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138520)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29229, by decide⟩ ⟨29230, by decide⟩ ⟨29231, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138520) = [(29229, 2), (29230, 2), (29231, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum212 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum213 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum214 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum212 (mem146 Elkies28.K28Q029.datum212 hm0) ⟨29229, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum213 (mem146 Elkies28.K28Q029.datum213 hm1) ⟨29230, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum214 (mem146 Elkies28.K28Q029.datum214 hm2) ⟨29231, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138520

namespace Row138521
local instance : Fact (Nat.Prime 340931) := ⟨Elkies28.K28Q029.datum217.prime⟩
noncomputable def split : SplitData 340931 where
  t0 := Elkies28.K28Q029.datum217.translatedRoot
  t1 := Elkies28.K28Q029.datum218.translatedRoot
  t2 := Elkies28.K28Q029.datum219.translatedRoot
  exponent := Elkies28.K28Q029.datum217.exponent
  root0 := Elkies28.K28Q029.datum217.root
  root1 := Elkies28.K28Q029.datum218.root
  root2 := Elkies28.K28Q029.datum219.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138521)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29234, by decide⟩ ⟨29235, by decide⟩ ⟨29236, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138521) = [(29234, 2), (29235, 2), (29236, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum217 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum218 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum219 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum217 (mem146 Elkies28.K28Q029.datum217 hm0) ⟨29234, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum218 (mem146 Elkies28.K28Q029.datum218 hm1) ⟨29235, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum219 (mem146 Elkies28.K28Q029.datum219 hm2) ⟨29236, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138521

namespace Row138522
local instance : Fact (Nat.Prime 340937) := ⟨Elkies28.K28Q029.datum220.prime⟩
noncomputable def split : SplitData 340937 where
  t0 := Elkies28.K28Q029.datum220.translatedRoot
  t1 := Elkies28.K28Q029.datum221.translatedRoot
  t2 := Elkies28.K28Q029.datum222.translatedRoot
  exponent := Elkies28.K28Q029.datum220.exponent
  root0 := Elkies28.K28Q029.datum220.root
  root1 := Elkies28.K28Q029.datum221.root
  root2 := Elkies28.K28Q029.datum222.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138522)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29237, by decide⟩ ⟨29238, by decide⟩ ⟨29239, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138522) = [(29237, 2), (29238, 2), (29239, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum220 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum221 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum222 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum220 (mem146 Elkies28.K28Q029.datum220 hm0) ⟨29237, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum221 (mem146 Elkies28.K28Q029.datum221 hm1) ⟨29238, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum222 (mem146 Elkies28.K28Q029.datum222 hm2) ⟨29239, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138522

namespace Row138523
local instance : Fact (Nat.Prime 341057) := ⟨Elkies28.K28Q029.datum226.prime⟩
noncomputable def split : SplitData 341057 where
  t0 := Elkies28.K28Q029.datum226.translatedRoot
  t1 := Elkies28.K28Q029.datum227.translatedRoot
  t2 := Elkies28.K28Q029.datum228.translatedRoot
  exponent := Elkies28.K28Q029.datum226.exponent
  root0 := Elkies28.K28Q029.datum226.root
  root1 := Elkies28.K28Q029.datum227.root
  root2 := Elkies28.K28Q029.datum228.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138523)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29243, by decide⟩ ⟨29244, by decide⟩ ⟨29245, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138523) = [(29243, 2), (29244, 2), (29245, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum226 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum227 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum228 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum226 (mem146 Elkies28.K28Q029.datum226 hm0) ⟨29243, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum227 (mem146 Elkies28.K28Q029.datum227 hm1) ⟨29244, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum228 (mem146 Elkies28.K28Q029.datum228 hm2) ⟨29245, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138523

namespace Row138524
local instance : Fact (Nat.Prime 341083) := ⟨Elkies28.K28Q029.datum230.prime⟩
noncomputable def split : SplitData 341083 where
  t0 := Elkies28.K28Q029.datum230.translatedRoot
  t1 := Elkies28.K28Q029.datum231.translatedRoot
  t2 := Elkies28.K28Q029.datum232.translatedRoot
  exponent := Elkies28.K28Q029.datum230.exponent
  root0 := Elkies28.K28Q029.datum230.root
  root1 := Elkies28.K28Q029.datum231.root
  root2 := Elkies28.K28Q029.datum232.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138524)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29247, by decide⟩ ⟨29248, by decide⟩ ⟨29249, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138524) = [(29247, 2), (29248, 2), (29249, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum230 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum231 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum232 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum230 (mem146 Elkies28.K28Q029.datum230 hm0) ⟨29247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum231 (mem146 Elkies28.K28Q029.datum231 hm1) ⟨29248, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum232 (mem146 Elkies28.K28Q029.datum232 hm2) ⟨29249, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138524

namespace Row138525
local instance : Fact (Nat.Prime 341281) := ⟨Elkies28.K28Q029.datum239.prime⟩
noncomputable def split : SplitData 341281 where
  t0 := Elkies28.K28Q029.datum239.translatedRoot
  t1 := Elkies28.K28Q029.datum240.translatedRoot
  t2 := Elkies28.K28Q029.datum241.translatedRoot
  exponent := Elkies28.K28Q029.datum239.exponent
  root0 := Elkies28.K28Q029.datum239.root
  root1 := Elkies28.K28Q029.datum240.root
  root2 := Elkies28.K28Q029.datum241.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138525)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29256, by decide⟩ ⟨29257, by decide⟩ ⟨29258, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138525) = [(29256, 2), (29257, 2), (29258, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum239 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum240 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum241 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum239 (mem146 Elkies28.K28Q029.datum239 hm0) ⟨29256, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum240 (mem146 Elkies28.K28Q029.datum240 hm1) ⟨29257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum241 (mem146 Elkies28.K28Q029.datum241 hm2) ⟨29258, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138525

namespace Row138526
local instance : Fact (Nat.Prime 341321) := ⟨Elkies28.K28Q029.datum244.prime⟩
noncomputable def split : SplitData 341321 where
  t0 := Elkies28.K28Q029.datum244.translatedRoot
  t1 := Elkies28.K28Q029.datum245.translatedRoot
  t2 := Elkies28.K28Q029.datum246.translatedRoot
  exponent := Elkies28.K28Q029.datum244.exponent
  root0 := Elkies28.K28Q029.datum244.root
  root1 := Elkies28.K28Q029.datum245.root
  root2 := Elkies28.K28Q029.datum246.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138526)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29261, by decide⟩ ⟨29262, by decide⟩ ⟨29263, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138526) = [(29261, 2), (29262, 2), (29263, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum244 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum245 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum246 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum244 (mem146 Elkies28.K28Q029.datum244 hm0) ⟨29261, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum245 (mem146 Elkies28.K28Q029.datum245 hm1) ⟨29262, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum246 (mem146 Elkies28.K28Q029.datum246 hm2) ⟨29263, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138526

namespace Row138527
local instance : Fact (Nat.Prime 341333) := ⟨Elkies28.K28Q029.datum247.prime⟩
noncomputable def split : SplitData 341333 where
  t0 := Elkies28.K28Q029.datum247.translatedRoot
  t1 := Elkies28.K28Q029.datum248.translatedRoot
  t2 := Elkies28.K28Q029.datum249.translatedRoot
  exponent := Elkies28.K28Q029.datum247.exponent
  root0 := Elkies28.K28Q029.datum247.root
  root1 := Elkies28.K28Q029.datum248.root
  root2 := Elkies28.K28Q029.datum249.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138527)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29264, by decide⟩ ⟨29265, by decide⟩ ⟨29266, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138527) = [(29264, 2), (29265, 2), (29266, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum247 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum248 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum249 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum247 (mem146 Elkies28.K28Q029.datum247 hm0) ⟨29264, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum248 (mem146 Elkies28.K28Q029.datum248 hm1) ⟨29265, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum249 (mem146 Elkies28.K28Q029.datum249 hm2) ⟨29266, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138527

namespace Row138528
local instance : Fact (Nat.Prime 341423) := ⟨Elkies28.K28Q029.datum251.prime⟩
noncomputable def split : SplitData 341423 where
  t0 := Elkies28.K28Q029.datum251.translatedRoot
  t1 := Elkies28.K28Q029.datum252.translatedRoot
  t2 := Elkies28.K28Q029.datum253.translatedRoot
  exponent := Elkies28.K28Q029.datum251.exponent
  root0 := Elkies28.K28Q029.datum251.root
  root1 := Elkies28.K28Q029.datum252.root
  root2 := Elkies28.K28Q029.datum253.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138528)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29268, by decide⟩ ⟨29269, by decide⟩ ⟨29270, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138528) = [(29268, 2), (29269, 2), (29270, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum251 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum252 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum253 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum251 (mem146 Elkies28.K28Q029.datum251 hm0) ⟨29268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum252 (mem146 Elkies28.K28Q029.datum252 hm1) ⟨29269, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum253 (mem146 Elkies28.K28Q029.datum253 hm2) ⟨29270, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138528

namespace Row138529
local instance : Fact (Nat.Prime 341443) := ⟨Elkies28.K28Q029.datum254.prime⟩
noncomputable def split : SplitData 341443 where
  t0 := Elkies28.K28Q029.datum254.translatedRoot
  t1 := Elkies28.K28Q029.datum255.translatedRoot
  t2 := Elkies28.K28Q029.datum256.translatedRoot
  exponent := Elkies28.K28Q029.datum254.exponent
  root0 := Elkies28.K28Q029.datum254.root
  root1 := Elkies28.K28Q029.datum255.root
  root2 := Elkies28.K28Q029.datum256.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138529)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29271, by decide⟩ ⟨29272, by decide⟩ ⟨29273, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138529) = [(29271, 2), (29272, 2), (29273, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum254 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum255 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum256 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum254 (mem146 Elkies28.K28Q029.datum254 hm0) ⟨29271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum255 (mem146 Elkies28.K28Q029.datum255 hm1) ⟨29272, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum256 (mem146 Elkies28.K28Q029.datum256 hm2) ⟨29273, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138529

namespace Row138530
local instance : Fact (Nat.Prime 341447) := ⟨Elkies28.K28Q029.datum257.prime⟩
noncomputable def split : SplitData 341447 where
  t0 := Elkies28.K28Q029.datum257.translatedRoot
  t1 := Elkies28.K28Q029.datum258.translatedRoot
  t2 := Elkies28.K28Q029.datum259.translatedRoot
  exponent := Elkies28.K28Q029.datum257.exponent
  root0 := Elkies28.K28Q029.datum257.root
  root1 := Elkies28.K28Q029.datum258.root
  root2 := Elkies28.K28Q029.datum259.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138530)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29274, by decide⟩ ⟨29275, by decide⟩ ⟨29276, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138530) = [(29274, 2), (29275, 2), (29276, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum257 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum258 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum259 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum257 (mem146 Elkies28.K28Q029.datum257 hm0) ⟨29274, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum258 (mem146 Elkies28.K28Q029.datum258 hm1) ⟨29275, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum259 (mem146 Elkies28.K28Q029.datum259 hm2) ⟨29276, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138530

namespace Row138531
local instance : Fact (Nat.Prime 341521) := ⟨Elkies28.K28Q029.datum263.prime⟩
noncomputable def split : SplitData 341521 where
  t0 := Elkies28.K28Q029.datum263.translatedRoot
  t1 := Elkies28.K28Q029.datum264.translatedRoot
  t2 := Elkies28.K28Q029.datum265.translatedRoot
  exponent := Elkies28.K28Q029.datum263.exponent
  root0 := Elkies28.K28Q029.datum263.root
  root1 := Elkies28.K28Q029.datum264.root
  root2 := Elkies28.K28Q029.datum265.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138531)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29280, by decide⟩ ⟨29281, by decide⟩ ⟨29282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138531) = [(29280, 2), (29281, 2), (29282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum263 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum264 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum265 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum263 (mem146 Elkies28.K28Q029.datum263 hm0) ⟨29280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum264 (mem146 Elkies28.K28Q029.datum264 hm1) ⟨29281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum265 (mem146 Elkies28.K28Q029.datum265 hm2) ⟨29282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138531

namespace Row138532
local instance : Fact (Nat.Prime 341597) := ⟨Elkies28.K28Q029.datum268.prime⟩
noncomputable def split : SplitData 341597 where
  t0 := Elkies28.K28Q029.datum268.translatedRoot
  t1 := Elkies28.K28Q029.datum269.translatedRoot
  t2 := Elkies28.K28Q029.datum270.translatedRoot
  exponent := Elkies28.K28Q029.datum268.exponent
  root0 := Elkies28.K28Q029.datum268.root
  root1 := Elkies28.K28Q029.datum269.root
  root2 := Elkies28.K28Q029.datum270.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138532)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29285, by decide⟩ ⟨29286, by decide⟩ ⟨29287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138532) = [(29285, 2), (29286, 2), (29287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum268 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum269 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum270 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum268 (mem146 Elkies28.K28Q029.datum268 hm0) ⟨29285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum269 (mem146 Elkies28.K28Q029.datum269 hm1) ⟨29286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum270 (mem146 Elkies28.K28Q029.datum270 hm2) ⟨29287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138532

namespace Row138533
local instance : Fact (Nat.Prime 341603) := ⟨Elkies28.K28Q029.datum271.prime⟩
noncomputable def split : SplitData 341603 where
  t0 := Elkies28.K28Q029.datum271.translatedRoot
  t1 := Elkies28.K28Q029.datum272.translatedRoot
  t2 := Elkies28.K28Q029.datum273.translatedRoot
  exponent := Elkies28.K28Q029.datum271.exponent
  root0 := Elkies28.K28Q029.datum271.root
  root1 := Elkies28.K28Q029.datum272.root
  root2 := Elkies28.K28Q029.datum273.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138533)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29288, by decide⟩ ⟨29289, by decide⟩ ⟨29290, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138533) = [(29288, 2), (29289, 2), (29290, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum271 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum272 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum273 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum271 (mem146 Elkies28.K28Q029.datum271 hm0) ⟨29288, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum272 (mem146 Elkies28.K28Q029.datum272 hm1) ⟨29289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum273 (mem146 Elkies28.K28Q029.datum273 hm2) ⟨29290, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138533

namespace Row138534
local instance : Fact (Nat.Prime 341743) := ⟨Elkies28.K28Q029.datum277.prime⟩
noncomputable def split : SplitData 341743 where
  t0 := Elkies28.K28Q029.datum277.translatedRoot
  t1 := Elkies28.K28Q029.datum278.translatedRoot
  t2 := Elkies28.K28Q029.datum279.translatedRoot
  exponent := Elkies28.K28Q029.datum277.exponent
  root0 := Elkies28.K28Q029.datum277.root
  root1 := Elkies28.K28Q029.datum278.root
  root2 := Elkies28.K28Q029.datum279.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138534)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29294, by decide⟩ ⟨29295, by decide⟩ ⟨29296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138534) = [(29294, 2), (29295, 2), (29296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum277 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum278 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum279 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum277 (mem146 Elkies28.K28Q029.datum277 hm0) ⟨29294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum278 (mem146 Elkies28.K28Q029.datum278 hm1) ⟨29295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum279 (mem146 Elkies28.K28Q029.datum279 hm2) ⟨29296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138534

namespace Row138535
local instance : Fact (Nat.Prime 341749) := ⟨Elkies28.K28Q029.datum280.prime⟩
noncomputable def split : SplitData 341749 where
  t0 := Elkies28.K28Q029.datum280.translatedRoot
  t1 := Elkies28.K28Q029.datum281.translatedRoot
  t2 := Elkies28.K28Q029.datum282.translatedRoot
  exponent := Elkies28.K28Q029.datum280.exponent
  root0 := Elkies28.K28Q029.datum280.root
  root1 := Elkies28.K28Q029.datum281.root
  root2 := Elkies28.K28Q029.datum282.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138535)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29297, by decide⟩ ⟨29298, by decide⟩ ⟨29299, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138535) = [(29297, 2), (29298, 2), (29299, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum280 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum281 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum282 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum280 (mem146 Elkies28.K28Q029.datum280 hm0) ⟨29297, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum281 (mem146 Elkies28.K28Q029.datum281 hm1) ⟨29298, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum282 (mem146 Elkies28.K28Q029.datum282 hm2) ⟨29299, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138535

namespace Row138536
local instance : Fact (Nat.Prime 341813) := ⟨Elkies28.K28Q029.datum284.prime⟩
noncomputable def split : SplitData 341813 where
  t0 := Elkies28.K28Q029.datum284.translatedRoot
  t1 := Elkies28.K28Q029.datum285.translatedRoot
  t2 := Elkies28.K28Q029.datum286.translatedRoot
  exponent := Elkies28.K28Q029.datum284.exponent
  root0 := Elkies28.K28Q029.datum284.root
  root1 := Elkies28.K28Q029.datum285.root
  root2 := Elkies28.K28Q029.datum286.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138536)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29301, by decide⟩ ⟨29302, by decide⟩ ⟨29303, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138536) = [(29301, 2), (29302, 2), (29303, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum284 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum285 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum286 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum284 (mem146 Elkies28.K28Q029.datum284 hm0) ⟨29301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum285 (mem146 Elkies28.K28Q029.datum285 hm1) ⟨29302, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum286 (mem146 Elkies28.K28Q029.datum286 hm2) ⟨29303, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138536

namespace Row138537
local instance : Fact (Nat.Prime 341947) := ⟨Elkies28.K28Q029.datum291.prime⟩
noncomputable def split : SplitData 341947 where
  t0 := Elkies28.K28Q029.datum291.translatedRoot
  t1 := Elkies28.K28Q029.datum292.translatedRoot
  t2 := Elkies28.K28Q029.datum293.translatedRoot
  exponent := Elkies28.K28Q029.datum291.exponent
  root0 := Elkies28.K28Q029.datum291.root
  root1 := Elkies28.K28Q029.datum292.root
  root2 := Elkies28.K28Q029.datum293.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138537)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29308, by decide⟩ ⟨29309, by decide⟩ ⟨29310, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138537) = [(29308, 2), (29309, 2), (29310, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum291 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum292 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum293 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum291 (mem146 Elkies28.K28Q029.datum291 hm0) ⟨29308, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum292 (mem146 Elkies28.K28Q029.datum292 hm1) ⟨29309, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum293 (mem146 Elkies28.K28Q029.datum293 hm2) ⟨29310, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138537

namespace Row138538
local instance : Fact (Nat.Prime 342061) := ⟨Elkies28.K28Q029.datum301.prime⟩
noncomputable def split : SplitData 342061 where
  t0 := Elkies28.K28Q029.datum301.translatedRoot
  t1 := Elkies28.K28Q029.datum302.translatedRoot
  t2 := Elkies28.K28Q029.datum303.translatedRoot
  exponent := Elkies28.K28Q029.datum301.exponent
  root0 := Elkies28.K28Q029.datum301.root
  root1 := Elkies28.K28Q029.datum302.root
  root2 := Elkies28.K28Q029.datum303.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138538)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29318, by decide⟩ ⟨29319, by decide⟩ ⟨29320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138538) = [(29318, 2), (29319, 2), (29320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum301 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum302 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum303 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum301 (mem146 Elkies28.K28Q029.datum301 hm0) ⟨29318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum302 (mem146 Elkies28.K28Q029.datum302 hm1) ⟨29319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum303 (mem146 Elkies28.K28Q029.datum303 hm2) ⟨29320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138538

namespace Row138539
local instance : Fact (Nat.Prime 342071) := ⟨Elkies28.K28Q029.datum304.prime⟩
noncomputable def split : SplitData 342071 where
  t0 := Elkies28.K28Q029.datum304.translatedRoot
  t1 := Elkies28.K28Q029.datum305.translatedRoot
  t2 := Elkies28.K28Q029.datum306.translatedRoot
  exponent := Elkies28.K28Q029.datum304.exponent
  root0 := Elkies28.K28Q029.datum304.root
  root1 := Elkies28.K28Q029.datum305.root
  root2 := Elkies28.K28Q029.datum306.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138539)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29321, by decide⟩ ⟨29322, by decide⟩ ⟨29323, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138539) = [(29321, 2), (29322, 2), (29323, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum304 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum305 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum306 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum304 (mem146 Elkies28.K28Q029.datum304 hm0) ⟨29321, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum305 (mem146 Elkies28.K28Q029.datum305 hm1) ⟨29322, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum306 (mem146 Elkies28.K28Q029.datum306 hm2) ⟨29323, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138539

namespace Row138540
local instance : Fact (Nat.Prime 342101) := ⟨Elkies28.K28Q029.datum308.prime⟩
noncomputable def split : SplitData 342101 where
  t0 := Elkies28.K28Q029.datum308.translatedRoot
  t1 := Elkies28.K28Q029.datum309.translatedRoot
  t2 := Elkies28.K28Q029.datum310.translatedRoot
  exponent := Elkies28.K28Q029.datum308.exponent
  root0 := Elkies28.K28Q029.datum308.root
  root1 := Elkies28.K28Q029.datum309.root
  root2 := Elkies28.K28Q029.datum310.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138540)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29325, by decide⟩ ⟨29326, by decide⟩ ⟨29327, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138540) = [(29325, 2), (29326, 2), (29327, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum308 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum309 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum310 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum308 (mem146 Elkies28.K28Q029.datum308 hm0) ⟨29325, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum309 (mem146 Elkies28.K28Q029.datum309 hm1) ⟨29326, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum310 (mem146 Elkies28.K28Q029.datum310 hm2) ⟨29327, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138540

namespace Row138541
local instance : Fact (Nat.Prime 342179) := ⟨Elkies28.K28Q029.datum311.prime⟩
noncomputable def split : SplitData 342179 where
  t0 := Elkies28.K28Q029.datum311.translatedRoot
  t1 := Elkies28.K28Q029.datum312.translatedRoot
  t2 := Elkies28.K28Q029.datum313.translatedRoot
  exponent := Elkies28.K28Q029.datum311.exponent
  root0 := Elkies28.K28Q029.datum311.root
  root1 := Elkies28.K28Q029.datum312.root
  root2 := Elkies28.K28Q029.datum313.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138541)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29328, by decide⟩ ⟨29329, by decide⟩ ⟨29330, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138541) = [(29328, 2), (29329, 2), (29330, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum311 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum312 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum313 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum311 (mem146 Elkies28.K28Q029.datum311 hm0) ⟨29328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum312 (mem146 Elkies28.K28Q029.datum312 hm1) ⟨29329, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum313 (mem146 Elkies28.K28Q029.datum313 hm2) ⟨29330, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138541

namespace Row138542
local instance : Fact (Nat.Prime 342211) := ⟨Elkies28.K28Q029.datum315.prime⟩
noncomputable def split : SplitData 342211 where
  t0 := Elkies28.K28Q029.datum315.translatedRoot
  t1 := Elkies28.K28Q029.datum316.translatedRoot
  t2 := Elkies28.K28Q029.datum317.translatedRoot
  exponent := Elkies28.K28Q029.datum315.exponent
  root0 := Elkies28.K28Q029.datum315.root
  root1 := Elkies28.K28Q029.datum316.root
  root2 := Elkies28.K28Q029.datum317.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138542)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29332, by decide⟩ ⟨29333, by decide⟩ ⟨29334, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138542) = [(29332, 2), (29333, 2), (29334, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum315 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum316 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum317 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum315 (mem146 Elkies28.K28Q029.datum315 hm0) ⟨29332, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum316 (mem146 Elkies28.K28Q029.datum316 hm1) ⟨29333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum317 (mem146 Elkies28.K28Q029.datum317 hm2) ⟨29334, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138542

namespace Row138543
local instance : Fact (Nat.Prime 342299) := ⟨Elkies28.K28Q029.datum321.prime⟩
noncomputable def split : SplitData 342299 where
  t0 := Elkies28.K28Q029.datum321.translatedRoot
  t1 := Elkies28.K28Q029.datum322.translatedRoot
  t2 := Elkies28.K28Q029.datum323.translatedRoot
  exponent := Elkies28.K28Q029.datum321.exponent
  root0 := Elkies28.K28Q029.datum321.root
  root1 := Elkies28.K28Q029.datum322.root
  root2 := Elkies28.K28Q029.datum323.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138543)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29338, by decide⟩ ⟨29339, by decide⟩ ⟨29340, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138543) = [(29338, 2), (29339, 2), (29340, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum321 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum322 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum323 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum321 (mem146 Elkies28.K28Q029.datum321 hm0) ⟨29338, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum322 (mem146 Elkies28.K28Q029.datum322 hm1) ⟨29339, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum323 (mem146 Elkies28.K28Q029.datum323 hm2) ⟨29340, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138543

namespace Row138544
local instance : Fact (Nat.Prime 342337) := ⟨Elkies28.K28Q029.datum325.prime⟩
noncomputable def split : SplitData 342337 where
  t0 := Elkies28.K28Q029.datum325.translatedRoot
  t1 := Elkies28.K28Q029.datum326.translatedRoot
  t2 := Elkies28.K28Q029.datum327.translatedRoot
  exponent := Elkies28.K28Q029.datum325.exponent
  root0 := Elkies28.K28Q029.datum325.root
  root1 := Elkies28.K28Q029.datum326.root
  root2 := Elkies28.K28Q029.datum327.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138544)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29342, by decide⟩ ⟨29343, by decide⟩ ⟨29344, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138544) = [(29342, 2), (29343, 2), (29344, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum325 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum326 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum327 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum325 (mem146 Elkies28.K28Q029.datum325 hm0) ⟨29342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum326 (mem146 Elkies28.K28Q029.datum326 hm1) ⟨29343, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum327 (mem146 Elkies28.K28Q029.datum327 hm2) ⟨29344, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138544

namespace Row138545
local instance : Fact (Nat.Prime 342341) := ⟨Elkies28.K28Q029.datum328.prime⟩
noncomputable def split : SplitData 342341 where
  t0 := Elkies28.K28Q029.datum328.translatedRoot
  t1 := Elkies28.K28Q029.datum329.translatedRoot
  t2 := Elkies28.K28Q029.datum330.translatedRoot
  exponent := Elkies28.K28Q029.datum328.exponent
  root0 := Elkies28.K28Q029.datum328.root
  root1 := Elkies28.K28Q029.datum329.root
  root2 := Elkies28.K28Q029.datum330.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138545)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29345, by decide⟩ ⟨29346, by decide⟩ ⟨29347, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138545) = [(29345, 2), (29346, 2), (29347, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum328 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum329 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum330 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum328 (mem146 Elkies28.K28Q029.datum328 hm0) ⟨29345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum329 (mem146 Elkies28.K28Q029.datum329 hm1) ⟨29346, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum330 (mem146 Elkies28.K28Q029.datum330 hm2) ⟨29347, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138545

namespace Row138546
local instance : Fact (Nat.Prime 342347) := ⟨Elkies28.K28Q029.datum332.prime⟩
noncomputable def split : SplitData 342347 where
  t0 := Elkies28.K28Q029.datum332.translatedRoot
  t1 := Elkies28.K28Q029.datum333.translatedRoot
  t2 := Elkies28.K28Q029.datum334.translatedRoot
  exponent := Elkies28.K28Q029.datum332.exponent
  root0 := Elkies28.K28Q029.datum332.root
  root1 := Elkies28.K28Q029.datum333.root
  root2 := Elkies28.K28Q029.datum334.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138546)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29349, by decide⟩ ⟨29350, by decide⟩ ⟨29351, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138546) = [(29349, 2), (29350, 2), (29351, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum332 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum333 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum334 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum332 (mem146 Elkies28.K28Q029.datum332 hm0) ⟨29349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum333 (mem146 Elkies28.K28Q029.datum333 hm1) ⟨29350, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum334 (mem146 Elkies28.K28Q029.datum334 hm2) ⟨29351, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138546

namespace Row138547
local instance : Fact (Nat.Prime 342373) := ⟨Elkies28.K28Q029.datum337.prime⟩
noncomputable def split : SplitData 342373 where
  t0 := Elkies28.K28Q029.datum337.translatedRoot
  t1 := Elkies28.K28Q029.datum338.translatedRoot
  t2 := Elkies28.K28Q029.datum339.translatedRoot
  exponent := Elkies28.K28Q029.datum337.exponent
  root0 := Elkies28.K28Q029.datum337.root
  root1 := Elkies28.K28Q029.datum338.root
  root2 := Elkies28.K28Q029.datum339.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 138547)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨29354, by decide⟩ ⟨29355, by decide⟩ ⟨29356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 138547) = [(29354, 2), (29355, 2), (29356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum337 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum338 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Q029.datum339 ∈ Elkies28.K28C146.rawData := by simp [Elkies28.K28C146.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Q029.datum337 (mem146 Elkies28.K28Q029.datum337 hm0) ⟨29354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum338 (mem146 Elkies28.K28Q029.datum338 hm1) ⟨29355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Q029.datum339 (mem146 Elkies28.K28Q029.datum339 hm2) ⟨29356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row138547

def part000 : List (Fin 149155) := [rowFin 138448, rowFin 138449, rowFin 138450, rowFin 138451, rowFin 138452, rowFin 138453, rowFin 138454, rowFin 138455, rowFin 138456, rowFin 138457]

def part001 : List (Fin 149155) := [rowFin 138458, rowFin 138459, rowFin 138460, rowFin 138461, rowFin 138462, rowFin 138463, rowFin 138464, rowFin 138465, rowFin 138466, rowFin 138467]

def part002 : List (Fin 149155) := [rowFin 138468, rowFin 138469, rowFin 138470, rowFin 138471, rowFin 138472, rowFin 138473, rowFin 138474, rowFin 138475, rowFin 138476, rowFin 138477]

def part003 : List (Fin 149155) := [rowFin 138478, rowFin 138479, rowFin 138480, rowFin 138481, rowFin 138482, rowFin 138483, rowFin 138484, rowFin 138485, rowFin 138486, rowFin 138487]

def part004 : List (Fin 149155) := [rowFin 138488, rowFin 138489, rowFin 138490, rowFin 138491, rowFin 138492, rowFin 138493, rowFin 138494, rowFin 138495, rowFin 138496, rowFin 138497]

def part005 : List (Fin 149155) := [rowFin 138498, rowFin 138499, rowFin 138500, rowFin 138501, rowFin 138502, rowFin 138503, rowFin 138504, rowFin 138505, rowFin 138506, rowFin 138507]

def part006 : List (Fin 149155) := [rowFin 138508, rowFin 138509, rowFin 138510, rowFin 138511, rowFin 138512, rowFin 138513, rowFin 138514, rowFin 138515, rowFin 138516, rowFin 138517]

def part007 : List (Fin 149155) := [rowFin 138518, rowFin 138519, rowFin 138520, rowFin 138521, rowFin 138522, rowFin 138523, rowFin 138524, rowFin 138525, rowFin 138526, rowFin 138527]

def part008 : List (Fin 149155) := [rowFin 138528, rowFin 138529, rowFin 138530, rowFin 138531, rowFin 138532, rowFin 138533, rowFin 138534, rowFin 138535, rowFin 138536, rowFin 138537]

def part009 : List (Fin 149155) := [rowFin 138538, rowFin 138539, rowFin 138540, rowFin 138541, rowFin 138542, rowFin 138543, rowFin 138544, rowFin 138545, rowFin 138546, rowFin 138547]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138448.done (And.intro Row138449.done (And.intro Row138450.done (And.intro Row138451.done (And.intro Row138452.done (And.intro Row138453.done (And.intro Row138454.done (And.intro Row138455.done (And.intro Row138456.done (Row138457.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138458.done (And.intro Row138459.done (And.intro Row138460.done (And.intro Row138461.done (And.intro Row138462.done (And.intro Row138463.done (And.intro Row138464.done (And.intro Row138465.done (And.intro Row138466.done (Row138467.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138468.done (And.intro Row138469.done (And.intro Row138470.done (And.intro Row138471.done (And.intro Row138472.done (And.intro Row138473.done (And.intro Row138474.done (And.intro Row138475.done (And.intro Row138476.done (Row138477.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138478.done (And.intro Row138479.done (And.intro Row138480.done (And.intro Row138481.done (And.intro Row138482.done (And.intro Row138483.done (And.intro Row138484.done (And.intro Row138485.done (And.intro Row138486.done (Row138487.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138488.done (And.intro Row138489.done (And.intro Row138490.done (And.intro Row138491.done (And.intro Row138492.done (And.intro Row138493.done (And.intro Row138494.done (And.intro Row138495.done (And.intro Row138496.done (Row138497.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138498.done (And.intro Row138499.done (And.intro Row138500.done (And.intro Row138501.done (And.intro Row138502.done (And.intro Row138503.done (And.intro Row138504.done (And.intro Row138505.done (And.intro Row138506.done (Row138507.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138508.done (And.intro Row138509.done (And.intro Row138510.done (And.intro Row138511.done (And.intro Row138512.done (And.intro Row138513.done (And.intro Row138514.done (And.intro Row138515.done (And.intro Row138516.done (Row138517.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138518.done (And.intro Row138519.done (And.intro Row138520.done (And.intro Row138521.done (And.intro Row138522.done (And.intro Row138523.done (And.intro Row138524.done (And.intro Row138525.done (And.intro Row138526.done (Row138527.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138528.done (And.intro Row138529.done (And.intro Row138530.done (And.intro Row138531.done (And.intro Row138532.done (And.intro Row138533.done (And.intro Row138534.done (And.intro Row138535.done (And.intro Row138536.done (Row138537.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row138538.done (And.intro Row138539.done (And.intro Row138540.done (And.intro Row138541.done (And.intro Row138542.done (And.intro Row138543.done (And.intro Row138544.done (And.intro Row138545.done (And.intro Row138546.done (Row138547.done)))))))))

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
end Elkies28.ScalarShards.G049
