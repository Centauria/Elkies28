import K28ScalarFibre
import K28ScalarCSR
import K28RawLookup
import K28ScalarIndex
import roots.K28Z037
import roots.K28Z038

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

open NumberField IsDedekindDomain

namespace Elkies28.ScalarShards.G143
noncomputable section

open Elkies28.K28ScalarFibre Elkies28.K28ScalarCSR
open Elkies28.K28OrdinaryPresentation Elkies28.PackedCSR
open Elkies28.K28RawLookup Elkies28.K28ScalarIndex

private lemma mem424 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C424.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))))))))))

private lemma mem425 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C425.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))))

private lemma mem426 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C426.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))))))))

private lemma mem427 (d : Elkies28.K28RootDatum.Datum)
    (h : Elkies28.K28Column.ofDatum d ∈ Elkies28.K28C427.rawData) :
    Elkies28.K28Column.ofDatum d ∈ rawData := by
  simp only [rawData, Elkies28.K28T02N000.rawData, Elkies28.K28T01N006.rawData,
    Elkies28.K28T00N053.rawData, List.mem_append]
  exact (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))))

namespace Row147848
local instance : Fact (Nat.Prime 1089523) := ⟨Elkies28.K28Z037.datum504.prime⟩
noncomputable def split : SplitData 1089523 where
  t0 := Elkies28.K28Z037.datum504.translatedRoot
  t1 := Elkies28.K28Z037.datum505.translatedRoot
  t2 := Elkies28.K28Z037.datum506.translatedRoot
  exponent := Elkies28.K28Z037.datum504.exponent
  root0 := Elkies28.K28Z037.datum504.root
  root1 := Elkies28.K28Z037.datum505.root
  root2 := Elkies28.K28Z037.datum506.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147848)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84921, by decide⟩ ⟨84922, by decide⟩ ⟨84923, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147848) = [(84921, 2), (84922, 2), (84923, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum504 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum505 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum506 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum504 (mem424 Elkies28.K28Z037.datum504 hm0) ⟨84921, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum505 (mem424 Elkies28.K28Z037.datum505 hm1) ⟨84922, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum506 (mem424 Elkies28.K28Z037.datum506 hm2) ⟨84923, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147848

namespace Row147849
local instance : Fact (Nat.Prime 1089551) := ⟨Elkies28.K28Z037.datum507.prime⟩
noncomputable def split : SplitData 1089551 where
  t0 := Elkies28.K28Z037.datum507.translatedRoot
  t1 := Elkies28.K28Z037.datum508.translatedRoot
  t2 := Elkies28.K28Z037.datum509.translatedRoot
  exponent := Elkies28.K28Z037.datum507.exponent
  root0 := Elkies28.K28Z037.datum507.root
  root1 := Elkies28.K28Z037.datum508.root
  root2 := Elkies28.K28Z037.datum509.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147849)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84924, by decide⟩ ⟨84925, by decide⟩ ⟨84926, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147849) = [(84924, 2), (84925, 2), (84926, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum507 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum508 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum509 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum507 (mem424 Elkies28.K28Z037.datum507 hm0) ⟨84924, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum508 (mem424 Elkies28.K28Z037.datum508 hm1) ⟨84925, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum509 (mem424 Elkies28.K28Z037.datum509 hm2) ⟨84926, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147849

namespace Row147850
local instance : Fact (Nat.Prime 1089563) := ⟨Elkies28.K28Z037.datum510.prime⟩
noncomputable def split : SplitData 1089563 where
  t0 := Elkies28.K28Z037.datum510.translatedRoot
  t1 := Elkies28.K28Z037.datum511.translatedRoot
  t2 := Elkies28.K28Z037.datum512.translatedRoot
  exponent := Elkies28.K28Z037.datum510.exponent
  root0 := Elkies28.K28Z037.datum510.root
  root1 := Elkies28.K28Z037.datum511.root
  root2 := Elkies28.K28Z037.datum512.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147850)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84927, by decide⟩ ⟨84928, by decide⟩ ⟨84929, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147850) = [(84927, 2), (84928, 2), (84929, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum510 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum511 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum512 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum510 (mem424 Elkies28.K28Z037.datum510 hm0) ⟨84927, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum511 (mem424 Elkies28.K28Z037.datum511 hm1) ⟨84928, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum512 (mem424 Elkies28.K28Z037.datum512 hm2) ⟨84929, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147850

namespace Row147851
local instance : Fact (Nat.Prime 1089653) := ⟨Elkies28.K28Z037.datum514.prime⟩
noncomputable def split : SplitData 1089653 where
  t0 := Elkies28.K28Z037.datum514.translatedRoot
  t1 := Elkies28.K28Z037.datum515.translatedRoot
  t2 := Elkies28.K28Z037.datum516.translatedRoot
  exponent := Elkies28.K28Z037.datum514.exponent
  root0 := Elkies28.K28Z037.datum514.root
  root1 := Elkies28.K28Z037.datum515.root
  root2 := Elkies28.K28Z037.datum516.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147851)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84931, by decide⟩ ⟨84932, by decide⟩ ⟨84933, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147851) = [(84931, 2), (84932, 2), (84933, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum514 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum515 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum516 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum514 (mem424 Elkies28.K28Z037.datum514 hm0) ⟨84931, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum515 (mem424 Elkies28.K28Z037.datum515 hm1) ⟨84932, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum516 (mem424 Elkies28.K28Z037.datum516 hm2) ⟨84933, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147851

namespace Row147852
local instance : Fact (Nat.Prime 1089661) := ⟨Elkies28.K28Z037.datum517.prime⟩
noncomputable def split : SplitData 1089661 where
  t0 := Elkies28.K28Z037.datum517.translatedRoot
  t1 := Elkies28.K28Z037.datum518.translatedRoot
  t2 := Elkies28.K28Z037.datum519.translatedRoot
  exponent := Elkies28.K28Z037.datum517.exponent
  root0 := Elkies28.K28Z037.datum517.root
  root1 := Elkies28.K28Z037.datum518.root
  root2 := Elkies28.K28Z037.datum519.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147852)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84934, by decide⟩ ⟨84935, by decide⟩ ⟨84936, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147852) = [(84934, 2), (84935, 2), (84936, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum517 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum518 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum519 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum517 (mem424 Elkies28.K28Z037.datum517 hm0) ⟨84934, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum518 (mem424 Elkies28.K28Z037.datum518 hm1) ⟨84935, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum519 (mem424 Elkies28.K28Z037.datum519 hm2) ⟨84936, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147852

namespace Row147853
local instance : Fact (Nat.Prime 1090097) := ⟨Elkies28.K28Z037.datum536.prime⟩
noncomputable def split : SplitData 1090097 where
  t0 := Elkies28.K28Z037.datum536.translatedRoot
  t1 := Elkies28.K28Z037.datum537.translatedRoot
  t2 := Elkies28.K28Z037.datum538.translatedRoot
  exponent := Elkies28.K28Z037.datum536.exponent
  root0 := Elkies28.K28Z037.datum536.root
  root1 := Elkies28.K28Z037.datum537.root
  root2 := Elkies28.K28Z037.datum538.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147853)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84953, by decide⟩ ⟨84954, by decide⟩ ⟨84955, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147853) = [(84953, 2), (84954, 2), (84955, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum536 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum537 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum538 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum536 (mem424 Elkies28.K28Z037.datum536 hm0) ⟨84953, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum537 (mem424 Elkies28.K28Z037.datum537 hm1) ⟨84954, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum538 (mem424 Elkies28.K28Z037.datum538 hm2) ⟨84955, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147853

namespace Row147854
local instance : Fact (Nat.Prime 1090181) := ⟨Elkies28.K28Z037.datum542.prime⟩
noncomputable def split : SplitData 1090181 where
  t0 := Elkies28.K28Z037.datum542.translatedRoot
  t1 := Elkies28.K28Z037.datum543.translatedRoot
  t2 := Elkies28.K28Z037.datum544.translatedRoot
  exponent := Elkies28.K28Z037.datum542.exponent
  root0 := Elkies28.K28Z037.datum542.root
  root1 := Elkies28.K28Z037.datum543.root
  root2 := Elkies28.K28Z037.datum544.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147854)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84959, by decide⟩ ⟨84960, by decide⟩ ⟨84961, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147854) = [(84959, 2), (84960, 2), (84961, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum542 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum543 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum544 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum542 (mem424 Elkies28.K28Z037.datum542 hm0) ⟨84959, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum543 (mem424 Elkies28.K28Z037.datum543 hm1) ⟨84960, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum544 (mem424 Elkies28.K28Z037.datum544 hm2) ⟨84961, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147854

namespace Row147855
local instance : Fact (Nat.Prime 1090241) := ⟨Elkies28.K28Z037.datum548.prime⟩
noncomputable def split : SplitData 1090241 where
  t0 := Elkies28.K28Z037.datum548.translatedRoot
  t1 := Elkies28.K28Z037.datum549.translatedRoot
  t2 := Elkies28.K28Z037.datum550.translatedRoot
  exponent := Elkies28.K28Z037.datum548.exponent
  root0 := Elkies28.K28Z037.datum548.root
  root1 := Elkies28.K28Z037.datum549.root
  root2 := Elkies28.K28Z037.datum550.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147855)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84965, by decide⟩ ⟨84966, by decide⟩ ⟨84967, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147855) = [(84965, 2), (84966, 2), (84967, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum548 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum549 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum550 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum548 (mem424 Elkies28.K28Z037.datum548 hm0) ⟨84965, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum549 (mem424 Elkies28.K28Z037.datum549 hm1) ⟨84966, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum550 (mem424 Elkies28.K28Z037.datum550 hm2) ⟨84967, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147855

namespace Row147856
local instance : Fact (Nat.Prime 1090249) := ⟨Elkies28.K28Z037.datum551.prime⟩
noncomputable def split : SplitData 1090249 where
  t0 := Elkies28.K28Z037.datum551.translatedRoot
  t1 := Elkies28.K28Z037.datum552.translatedRoot
  t2 := Elkies28.K28Z037.datum553.translatedRoot
  exponent := Elkies28.K28Z037.datum551.exponent
  root0 := Elkies28.K28Z037.datum551.root
  root1 := Elkies28.K28Z037.datum552.root
  root2 := Elkies28.K28Z037.datum553.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147856)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84968, by decide⟩ ⟨84969, by decide⟩ ⟨84970, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147856) = [(84968, 2), (84969, 2), (84970, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum551 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum552 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum553 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum551 (mem424 Elkies28.K28Z037.datum551 hm0) ⟨84968, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum552 (mem424 Elkies28.K28Z037.datum552 hm1) ⟨84969, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum553 (mem424 Elkies28.K28Z037.datum553 hm2) ⟨84970, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147856

namespace Row147857
local instance : Fact (Nat.Prime 1090423) := ⟨Elkies28.K28Z037.datum561.prime⟩
noncomputable def split : SplitData 1090423 where
  t0 := Elkies28.K28Z037.datum561.translatedRoot
  t1 := Elkies28.K28Z037.datum562.translatedRoot
  t2 := Elkies28.K28Z037.datum563.translatedRoot
  exponent := Elkies28.K28Z037.datum561.exponent
  root0 := Elkies28.K28Z037.datum561.root
  root1 := Elkies28.K28Z037.datum562.root
  root2 := Elkies28.K28Z037.datum563.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147857)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84978, by decide⟩ ⟨84979, by decide⟩ ⟨84980, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147857) = [(84978, 2), (84979, 2), (84980, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum561 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum562 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum563 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum561 (mem424 Elkies28.K28Z037.datum561 hm0) ⟨84978, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum562 (mem424 Elkies28.K28Z037.datum562 hm1) ⟨84979, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum563 (mem424 Elkies28.K28Z037.datum563 hm2) ⟨84980, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147857

namespace Row147858
local instance : Fact (Nat.Prime 1090577) := ⟨Elkies28.K28Z037.datum570.prime⟩
noncomputable def split : SplitData 1090577 where
  t0 := Elkies28.K28Z037.datum570.translatedRoot
  t1 := Elkies28.K28Z037.datum571.translatedRoot
  t2 := Elkies28.K28Z037.datum572.translatedRoot
  exponent := Elkies28.K28Z037.datum570.exponent
  root0 := Elkies28.K28Z037.datum570.root
  root1 := Elkies28.K28Z037.datum571.root
  root2 := Elkies28.K28Z037.datum572.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147858)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84987, by decide⟩ ⟨84988, by decide⟩ ⟨84989, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147858) = [(84987, 2), (84988, 2), (84989, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum570 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum571 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum572 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum570 (mem424 Elkies28.K28Z037.datum570 hm0) ⟨84987, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum571 (mem424 Elkies28.K28Z037.datum571 hm1) ⟨84988, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum572 (mem424 Elkies28.K28Z037.datum572 hm2) ⟨84989, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147858

namespace Row147859
local instance : Fact (Nat.Prime 1090589) := ⟨Elkies28.K28Z037.datum573.prime⟩
noncomputable def split : SplitData 1090589 where
  t0 := Elkies28.K28Z037.datum573.translatedRoot
  t1 := Elkies28.K28Z037.datum574.translatedRoot
  t2 := Elkies28.K28Z037.datum575.translatedRoot
  exponent := Elkies28.K28Z037.datum573.exponent
  root0 := Elkies28.K28Z037.datum573.root
  root1 := Elkies28.K28Z037.datum574.root
  root2 := Elkies28.K28Z037.datum575.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147859)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84990, by decide⟩ ⟨84991, by decide⟩ ⟨84992, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147859) = [(84990, 2), (84991, 2), (84992, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum573 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum574 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum575 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum573 (mem424 Elkies28.K28Z037.datum573 hm0) ⟨84990, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum574 (mem424 Elkies28.K28Z037.datum574 hm1) ⟨84991, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum575 (mem424 Elkies28.K28Z037.datum575 hm2) ⟨84992, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147859

namespace Row147860
local instance : Fact (Nat.Prime 1090597) := ⟨Elkies28.K28Z037.datum576.prime⟩
noncomputable def split : SplitData 1090597 where
  t0 := Elkies28.K28Z037.datum576.translatedRoot
  t1 := Elkies28.K28Z037.datum577.translatedRoot
  t2 := Elkies28.K28Z037.datum578.translatedRoot
  exponent := Elkies28.K28Z037.datum576.exponent
  root0 := Elkies28.K28Z037.datum576.root
  root1 := Elkies28.K28Z037.datum577.root
  root2 := Elkies28.K28Z037.datum578.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147860)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84993, by decide⟩ ⟨84994, by decide⟩ ⟨84995, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147860) = [(84993, 2), (84994, 2), (84995, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum576 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum577 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum578 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum576 (mem424 Elkies28.K28Z037.datum576 hm0) ⟨84993, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum577 (mem424 Elkies28.K28Z037.datum577 hm1) ⟨84994, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum578 (mem424 Elkies28.K28Z037.datum578 hm2) ⟨84995, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147860

namespace Row147861
local instance : Fact (Nat.Prime 1090711) := ⟨Elkies28.K28Z037.datum582.prime⟩
noncomputable def split : SplitData 1090711 where
  t0 := Elkies28.K28Z037.datum582.translatedRoot
  t1 := Elkies28.K28Z037.datum583.translatedRoot
  t2 := Elkies28.K28Z037.datum584.translatedRoot
  exponent := Elkies28.K28Z037.datum582.exponent
  root0 := Elkies28.K28Z037.datum582.root
  root1 := Elkies28.K28Z037.datum583.root
  root2 := Elkies28.K28Z037.datum584.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147861)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨84999, by decide⟩ ⟨85000, by decide⟩ ⟨85001, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147861) = [(84999, 2), (85000, 2), (85001, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum582 ∈ Elkies28.K28C424.rawData := by simp [Elkies28.K28C424.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum583 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum584 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum582 (mem424 Elkies28.K28Z037.datum582 hm0) ⟨84999, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum583 (mem425 Elkies28.K28Z037.datum583 hm1) ⟨85000, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum584 (mem425 Elkies28.K28Z037.datum584 hm2) ⟨85001, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147861

namespace Row147862
local instance : Fact (Nat.Prime 1090759) := ⟨Elkies28.K28Z037.datum587.prime⟩
noncomputable def split : SplitData 1090759 where
  t0 := Elkies28.K28Z037.datum587.translatedRoot
  t1 := Elkies28.K28Z037.datum588.translatedRoot
  t2 := Elkies28.K28Z037.datum589.translatedRoot
  exponent := Elkies28.K28Z037.datum587.exponent
  root0 := Elkies28.K28Z037.datum587.root
  root1 := Elkies28.K28Z037.datum588.root
  root2 := Elkies28.K28Z037.datum589.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147862)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85004, by decide⟩ ⟨85005, by decide⟩ ⟨85006, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147862) = [(85004, 2), (85005, 2), (85006, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum587 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum588 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum589 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum587 (mem425 Elkies28.K28Z037.datum587 hm0) ⟨85004, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum588 (mem425 Elkies28.K28Z037.datum588 hm1) ⟨85005, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum589 (mem425 Elkies28.K28Z037.datum589 hm2) ⟨85006, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147862

namespace Row147863
local instance : Fact (Nat.Prime 1090891) := ⟨Elkies28.K28Z037.datum597.prime⟩
noncomputable def split : SplitData 1090891 where
  t0 := Elkies28.K28Z037.datum597.translatedRoot
  t1 := Elkies28.K28Z037.datum598.translatedRoot
  t2 := Elkies28.K28Z037.datum599.translatedRoot
  exponent := Elkies28.K28Z037.datum597.exponent
  root0 := Elkies28.K28Z037.datum597.root
  root1 := Elkies28.K28Z037.datum598.root
  root2 := Elkies28.K28Z037.datum599.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147863)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85014, by decide⟩ ⟨85015, by decide⟩ ⟨85016, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147863) = [(85014, 2), (85015, 2), (85016, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum597 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum598 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum599 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum597 (mem425 Elkies28.K28Z037.datum597 hm0) ⟨85014, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum598 (mem425 Elkies28.K28Z037.datum598 hm1) ⟨85015, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum599 (mem425 Elkies28.K28Z037.datum599 hm2) ⟨85016, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147863

namespace Row147864
local instance : Fact (Nat.Prime 1090919) := ⟨Elkies28.K28Z037.datum602.prime⟩
noncomputable def split : SplitData 1090919 where
  t0 := Elkies28.K28Z037.datum602.translatedRoot
  t1 := Elkies28.K28Z037.datum603.translatedRoot
  t2 := Elkies28.K28Z037.datum604.translatedRoot
  exponent := Elkies28.K28Z037.datum602.exponent
  root0 := Elkies28.K28Z037.datum602.root
  root1 := Elkies28.K28Z037.datum603.root
  root2 := Elkies28.K28Z037.datum604.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147864)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85019, by decide⟩ ⟨85020, by decide⟩ ⟨85021, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147864) = [(85019, 2), (85020, 2), (85021, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum602 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum603 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum604 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum602 (mem425 Elkies28.K28Z037.datum602 hm0) ⟨85019, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum603 (mem425 Elkies28.K28Z037.datum603 hm1) ⟨85020, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum604 (mem425 Elkies28.K28Z037.datum604 hm2) ⟨85021, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147864

namespace Row147865
local instance : Fact (Nat.Prime 1090997) := ⟨Elkies28.K28Z037.datum611.prime⟩
noncomputable def split : SplitData 1090997 where
  t0 := Elkies28.K28Z037.datum611.translatedRoot
  t1 := Elkies28.K28Z037.datum612.translatedRoot
  t2 := Elkies28.K28Z037.datum613.translatedRoot
  exponent := Elkies28.K28Z037.datum611.exponent
  root0 := Elkies28.K28Z037.datum611.root
  root1 := Elkies28.K28Z037.datum612.root
  root2 := Elkies28.K28Z037.datum613.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147865)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85028, by decide⟩ ⟨85029, by decide⟩ ⟨85030, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147865) = [(85028, 2), (85029, 2), (85030, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum611 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum612 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum613 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum611 (mem425 Elkies28.K28Z037.datum611 hm0) ⟨85028, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum612 (mem425 Elkies28.K28Z037.datum612 hm1) ⟨85029, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum613 (mem425 Elkies28.K28Z037.datum613 hm2) ⟨85030, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147865

namespace Row147866
local instance : Fact (Nat.Prime 1091021) := ⟨Elkies28.K28Z037.datum614.prime⟩
noncomputable def split : SplitData 1091021 where
  t0 := Elkies28.K28Z037.datum614.translatedRoot
  t1 := Elkies28.K28Z037.datum615.translatedRoot
  t2 := Elkies28.K28Z037.datum616.translatedRoot
  exponent := Elkies28.K28Z037.datum614.exponent
  root0 := Elkies28.K28Z037.datum614.root
  root1 := Elkies28.K28Z037.datum615.root
  root2 := Elkies28.K28Z037.datum616.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147866)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85031, by decide⟩ ⟨85032, by decide⟩ ⟨85033, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147866) = [(85031, 2), (85032, 2), (85033, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum614 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum615 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum616 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum614 (mem425 Elkies28.K28Z037.datum614 hm0) ⟨85031, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum615 (mem425 Elkies28.K28Z037.datum615 hm1) ⟨85032, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum616 (mem425 Elkies28.K28Z037.datum616 hm2) ⟨85033, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147866

namespace Row147867
local instance : Fact (Nat.Prime 1091063) := ⟨Elkies28.K28Z037.datum620.prime⟩
noncomputable def split : SplitData 1091063 where
  t0 := Elkies28.K28Z037.datum620.translatedRoot
  t1 := Elkies28.K28Z037.datum621.translatedRoot
  t2 := Elkies28.K28Z037.datum622.translatedRoot
  exponent := Elkies28.K28Z037.datum620.exponent
  root0 := Elkies28.K28Z037.datum620.root
  root1 := Elkies28.K28Z037.datum621.root
  root2 := Elkies28.K28Z037.datum622.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147867)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85037, by decide⟩ ⟨85038, by decide⟩ ⟨85039, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147867) = [(85037, 2), (85038, 2), (85039, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum620 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum621 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum622 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum620 (mem425 Elkies28.K28Z037.datum620 hm0) ⟨85037, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum621 (mem425 Elkies28.K28Z037.datum621 hm1) ⟨85038, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum622 (mem425 Elkies28.K28Z037.datum622 hm2) ⟨85039, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147867

namespace Row147868
local instance : Fact (Nat.Prime 1091329) := ⟨Elkies28.K28Z037.datum635.prime⟩
noncomputable def split : SplitData 1091329 where
  t0 := Elkies28.K28Z037.datum635.translatedRoot
  t1 := Elkies28.K28Z037.datum636.translatedRoot
  t2 := Elkies28.K28Z037.datum637.translatedRoot
  exponent := Elkies28.K28Z037.datum635.exponent
  root0 := Elkies28.K28Z037.datum635.root
  root1 := Elkies28.K28Z037.datum636.root
  root2 := Elkies28.K28Z037.datum637.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147868)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85052, by decide⟩ ⟨85053, by decide⟩ ⟨85054, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147868) = [(85052, 2), (85053, 2), (85054, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum635 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum636 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum637 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum635 (mem425 Elkies28.K28Z037.datum635 hm0) ⟨85052, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum636 (mem425 Elkies28.K28Z037.datum636 hm1) ⟨85053, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum637 (mem425 Elkies28.K28Z037.datum637 hm2) ⟨85054, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147868

namespace Row147869
local instance : Fact (Nat.Prime 1091399) := ⟨Elkies28.K28Z037.datum640.prime⟩
noncomputable def split : SplitData 1091399 where
  t0 := Elkies28.K28Z037.datum640.translatedRoot
  t1 := Elkies28.K28Z037.datum641.translatedRoot
  t2 := Elkies28.K28Z037.datum642.translatedRoot
  exponent := Elkies28.K28Z037.datum640.exponent
  root0 := Elkies28.K28Z037.datum640.root
  root1 := Elkies28.K28Z037.datum641.root
  root2 := Elkies28.K28Z037.datum642.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147869)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85057, by decide⟩ ⟨85058, by decide⟩ ⟨85059, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147869) = [(85057, 2), (85058, 2), (85059, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum640 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum641 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum642 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum640 (mem425 Elkies28.K28Z037.datum640 hm0) ⟨85057, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum641 (mem425 Elkies28.K28Z037.datum641 hm1) ⟨85058, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum642 (mem425 Elkies28.K28Z037.datum642 hm2) ⟨85059, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147869

namespace Row147870
local instance : Fact (Nat.Prime 1091459) := ⟨Elkies28.K28Z037.datum643.prime⟩
noncomputable def split : SplitData 1091459 where
  t0 := Elkies28.K28Z037.datum643.translatedRoot
  t1 := Elkies28.K28Z037.datum644.translatedRoot
  t2 := Elkies28.K28Z037.datum645.translatedRoot
  exponent := Elkies28.K28Z037.datum643.exponent
  root0 := Elkies28.K28Z037.datum643.root
  root1 := Elkies28.K28Z037.datum644.root
  root2 := Elkies28.K28Z037.datum645.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147870)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85060, by decide⟩ ⟨85061, by decide⟩ ⟨85062, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147870) = [(85060, 2), (85061, 2), (85062, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum643 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum644 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum645 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum643 (mem425 Elkies28.K28Z037.datum643 hm0) ⟨85060, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum644 (mem425 Elkies28.K28Z037.datum644 hm1) ⟨85061, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum645 (mem425 Elkies28.K28Z037.datum645 hm2) ⟨85062, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147870

namespace Row147871
local instance : Fact (Nat.Prime 1091617) := ⟨Elkies28.K28Z037.datum654.prime⟩
noncomputable def split : SplitData 1091617 where
  t0 := Elkies28.K28Z037.datum654.translatedRoot
  t1 := Elkies28.K28Z037.datum655.translatedRoot
  t2 := Elkies28.K28Z037.datum656.translatedRoot
  exponent := Elkies28.K28Z037.datum654.exponent
  root0 := Elkies28.K28Z037.datum654.root
  root1 := Elkies28.K28Z037.datum655.root
  root2 := Elkies28.K28Z037.datum656.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147871)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85071, by decide⟩ ⟨85072, by decide⟩ ⟨85073, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147871) = [(85071, 2), (85072, 2), (85073, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum654 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum655 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum656 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum654 (mem425 Elkies28.K28Z037.datum654 hm0) ⟨85071, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum655 (mem425 Elkies28.K28Z037.datum655 hm1) ⟨85072, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum656 (mem425 Elkies28.K28Z037.datum656 hm2) ⟨85073, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147871

namespace Row147872
local instance : Fact (Nat.Prime 1091663) := ⟨Elkies28.K28Z037.datum658.prime⟩
noncomputable def split : SplitData 1091663 where
  t0 := Elkies28.K28Z037.datum658.translatedRoot
  t1 := Elkies28.K28Z037.datum659.translatedRoot
  t2 := Elkies28.K28Z037.datum660.translatedRoot
  exponent := Elkies28.K28Z037.datum658.exponent
  root0 := Elkies28.K28Z037.datum658.root
  root1 := Elkies28.K28Z037.datum659.root
  root2 := Elkies28.K28Z037.datum660.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147872)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85075, by decide⟩ ⟨85076, by decide⟩ ⟨85077, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147872) = [(85075, 2), (85076, 2), (85077, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum658 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum659 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum660 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum658 (mem425 Elkies28.K28Z037.datum658 hm0) ⟨85075, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum659 (mem425 Elkies28.K28Z037.datum659 hm1) ⟨85076, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum660 (mem425 Elkies28.K28Z037.datum660 hm2) ⟨85077, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147872

namespace Row147873
local instance : Fact (Nat.Prime 1091687) := ⟨Elkies28.K28Z037.datum662.prime⟩
noncomputable def split : SplitData 1091687 where
  t0 := Elkies28.K28Z037.datum662.translatedRoot
  t1 := Elkies28.K28Z037.datum663.translatedRoot
  t2 := Elkies28.K28Z037.datum664.translatedRoot
  exponent := Elkies28.K28Z037.datum662.exponent
  root0 := Elkies28.K28Z037.datum662.root
  root1 := Elkies28.K28Z037.datum663.root
  root2 := Elkies28.K28Z037.datum664.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147873)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85079, by decide⟩ ⟨85080, by decide⟩ ⟨85081, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147873) = [(85079, 2), (85080, 2), (85081, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum662 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum663 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum664 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum662 (mem425 Elkies28.K28Z037.datum662 hm0) ⟨85079, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum663 (mem425 Elkies28.K28Z037.datum663 hm1) ⟨85080, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum664 (mem425 Elkies28.K28Z037.datum664 hm2) ⟨85081, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147873

namespace Row147874
local instance : Fact (Nat.Prime 1091749) := ⟨Elkies28.K28Z037.datum668.prime⟩
noncomputable def split : SplitData 1091749 where
  t0 := Elkies28.K28Z037.datum668.translatedRoot
  t1 := Elkies28.K28Z037.datum669.translatedRoot
  t2 := Elkies28.K28Z037.datum670.translatedRoot
  exponent := Elkies28.K28Z037.datum668.exponent
  root0 := Elkies28.K28Z037.datum668.root
  root1 := Elkies28.K28Z037.datum669.root
  root2 := Elkies28.K28Z037.datum670.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147874)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85085, by decide⟩ ⟨85086, by decide⟩ ⟨85087, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147874) = [(85085, 2), (85086, 2), (85087, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum668 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum669 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum670 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum668 (mem425 Elkies28.K28Z037.datum668 hm0) ⟨85085, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum669 (mem425 Elkies28.K28Z037.datum669 hm1) ⟨85086, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum670 (mem425 Elkies28.K28Z037.datum670 hm2) ⟨85087, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147874

namespace Row147875
local instance : Fact (Nat.Prime 1091777) := ⟨Elkies28.K28Z037.datum671.prime⟩
noncomputable def split : SplitData 1091777 where
  t0 := Elkies28.K28Z037.datum671.translatedRoot
  t1 := Elkies28.K28Z037.datum672.translatedRoot
  t2 := Elkies28.K28Z037.datum673.translatedRoot
  exponent := Elkies28.K28Z037.datum671.exponent
  root0 := Elkies28.K28Z037.datum671.root
  root1 := Elkies28.K28Z037.datum672.root
  root2 := Elkies28.K28Z037.datum673.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147875)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85088, by decide⟩ ⟨85089, by decide⟩ ⟨85090, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147875) = [(85088, 2), (85089, 2), (85090, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum671 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum672 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum673 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum671 (mem425 Elkies28.K28Z037.datum671 hm0) ⟨85088, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum672 (mem425 Elkies28.K28Z037.datum672 hm1) ⟨85089, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum673 (mem425 Elkies28.K28Z037.datum673 hm2) ⟨85090, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147875

namespace Row147876
local instance : Fact (Nat.Prime 1091887) := ⟨Elkies28.K28Z037.datum678.prime⟩
noncomputable def split : SplitData 1091887 where
  t0 := Elkies28.K28Z037.datum678.translatedRoot
  t1 := Elkies28.K28Z037.datum679.translatedRoot
  t2 := Elkies28.K28Z037.datum680.translatedRoot
  exponent := Elkies28.K28Z037.datum678.exponent
  root0 := Elkies28.K28Z037.datum678.root
  root1 := Elkies28.K28Z037.datum679.root
  root2 := Elkies28.K28Z037.datum680.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147876)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85095, by decide⟩ ⟨85096, by decide⟩ ⟨85097, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147876) = [(85095, 2), (85096, 2), (85097, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum678 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum679 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum680 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum678 (mem425 Elkies28.K28Z037.datum678 hm0) ⟨85095, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum679 (mem425 Elkies28.K28Z037.datum679 hm1) ⟨85096, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum680 (mem425 Elkies28.K28Z037.datum680 hm2) ⟨85097, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147876

namespace Row147877
local instance : Fact (Nat.Prime 1091957) := ⟨Elkies28.K28Z037.datum682.prime⟩
noncomputable def split : SplitData 1091957 where
  t0 := Elkies28.K28Z037.datum682.translatedRoot
  t1 := Elkies28.K28Z037.datum683.translatedRoot
  t2 := Elkies28.K28Z037.datum684.translatedRoot
  exponent := Elkies28.K28Z037.datum682.exponent
  root0 := Elkies28.K28Z037.datum682.root
  root1 := Elkies28.K28Z037.datum683.root
  root2 := Elkies28.K28Z037.datum684.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147877)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85099, by decide⟩ ⟨85100, by decide⟩ ⟨85101, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147877) = [(85099, 2), (85100, 2), (85101, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum682 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum683 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum684 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum682 (mem425 Elkies28.K28Z037.datum682 hm0) ⟨85099, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum683 (mem425 Elkies28.K28Z037.datum683 hm1) ⟨85100, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum684 (mem425 Elkies28.K28Z037.datum684 hm2) ⟨85101, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147877

namespace Row147878
local instance : Fact (Nat.Prime 1092173) := ⟨Elkies28.K28Z037.datum697.prime⟩
noncomputable def split : SplitData 1092173 where
  t0 := Elkies28.K28Z037.datum697.translatedRoot
  t1 := Elkies28.K28Z037.datum698.translatedRoot
  t2 := Elkies28.K28Z037.datum699.translatedRoot
  exponent := Elkies28.K28Z037.datum697.exponent
  root0 := Elkies28.K28Z037.datum697.root
  root1 := Elkies28.K28Z037.datum698.root
  root2 := Elkies28.K28Z037.datum699.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147878)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85114, by decide⟩ ⟨85115, by decide⟩ ⟨85116, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147878) = [(85114, 2), (85115, 2), (85116, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum697 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum698 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum699 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum697 (mem425 Elkies28.K28Z037.datum697 hm0) ⟨85114, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum698 (mem425 Elkies28.K28Z037.datum698 hm1) ⟨85115, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum699 (mem425 Elkies28.K28Z037.datum699 hm2) ⟨85116, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147878

namespace Row147879
local instance : Fact (Nat.Prime 1092229) := ⟨Elkies28.K28Z037.datum703.prime⟩
noncomputable def split : SplitData 1092229 where
  t0 := Elkies28.K28Z037.datum703.translatedRoot
  t1 := Elkies28.K28Z037.datum704.translatedRoot
  t2 := Elkies28.K28Z037.datum705.translatedRoot
  exponent := Elkies28.K28Z037.datum703.exponent
  root0 := Elkies28.K28Z037.datum703.root
  root1 := Elkies28.K28Z037.datum704.root
  root2 := Elkies28.K28Z037.datum705.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147879)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85120, by decide⟩ ⟨85121, by decide⟩ ⟨85122, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147879) = [(85120, 2), (85121, 2), (85122, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum703 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum704 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum705 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum703 (mem425 Elkies28.K28Z037.datum703 hm0) ⟨85120, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum704 (mem425 Elkies28.K28Z037.datum704 hm1) ⟨85121, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum705 (mem425 Elkies28.K28Z037.datum705 hm2) ⟨85122, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147879

namespace Row147880
local instance : Fact (Nat.Prime 1092353) := ⟨Elkies28.K28Z037.datum710.prime⟩
noncomputable def split : SplitData 1092353 where
  t0 := Elkies28.K28Z037.datum710.translatedRoot
  t1 := Elkies28.K28Z037.datum711.translatedRoot
  t2 := Elkies28.K28Z037.datum712.translatedRoot
  exponent := Elkies28.K28Z037.datum710.exponent
  root0 := Elkies28.K28Z037.datum710.root
  root1 := Elkies28.K28Z037.datum711.root
  root2 := Elkies28.K28Z037.datum712.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147880)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85127, by decide⟩ ⟨85128, by decide⟩ ⟨85129, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147880) = [(85127, 2), (85128, 2), (85129, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum710 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum711 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum712 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum710 (mem425 Elkies28.K28Z037.datum710 hm0) ⟨85127, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum711 (mem425 Elkies28.K28Z037.datum711 hm1) ⟨85128, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum712 (mem425 Elkies28.K28Z037.datum712 hm2) ⟨85129, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147880

namespace Row147881
local instance : Fact (Nat.Prime 1092379) := ⟨Elkies28.K28Z037.datum715.prime⟩
noncomputable def split : SplitData 1092379 where
  t0 := Elkies28.K28Z037.datum715.translatedRoot
  t1 := Elkies28.K28Z037.datum716.translatedRoot
  t2 := Elkies28.K28Z037.datum717.translatedRoot
  exponent := Elkies28.K28Z037.datum715.exponent
  root0 := Elkies28.K28Z037.datum715.root
  root1 := Elkies28.K28Z037.datum716.root
  root2 := Elkies28.K28Z037.datum717.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147881)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85132, by decide⟩ ⟨85133, by decide⟩ ⟨85134, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147881) = [(85132, 2), (85133, 2), (85134, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum715 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum716 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum717 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum715 (mem425 Elkies28.K28Z037.datum715 hm0) ⟨85132, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum716 (mem425 Elkies28.K28Z037.datum716 hm1) ⟨85133, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum717 (mem425 Elkies28.K28Z037.datum717 hm2) ⟨85134, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147881

namespace Row147882
local instance : Fact (Nat.Prime 1092583) := ⟨Elkies28.K28Z037.datum727.prime⟩
noncomputable def split : SplitData 1092583 where
  t0 := Elkies28.K28Z037.datum727.translatedRoot
  t1 := Elkies28.K28Z037.datum728.translatedRoot
  t2 := Elkies28.K28Z037.datum729.translatedRoot
  exponent := Elkies28.K28Z037.datum727.exponent
  root0 := Elkies28.K28Z037.datum727.root
  root1 := Elkies28.K28Z037.datum728.root
  root2 := Elkies28.K28Z037.datum729.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147882)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85144, by decide⟩ ⟨85145, by decide⟩ ⟨85146, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147882) = [(85144, 2), (85145, 2), (85146, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum727 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum728 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum729 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum727 (mem425 Elkies28.K28Z037.datum727 hm0) ⟨85144, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum728 (mem425 Elkies28.K28Z037.datum728 hm1) ⟨85145, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum729 (mem425 Elkies28.K28Z037.datum729 hm2) ⟨85146, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147882

namespace Row147883
local instance : Fact (Nat.Prime 1092629) := ⟨Elkies28.K28Z037.datum731.prime⟩
noncomputable def split : SplitData 1092629 where
  t0 := Elkies28.K28Z037.datum731.translatedRoot
  t1 := Elkies28.K28Z037.datum732.translatedRoot
  t2 := Elkies28.K28Z037.datum733.translatedRoot
  exponent := Elkies28.K28Z037.datum731.exponent
  root0 := Elkies28.K28Z037.datum731.root
  root1 := Elkies28.K28Z037.datum732.root
  root2 := Elkies28.K28Z037.datum733.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147883)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85148, by decide⟩ ⟨85149, by decide⟩ ⟨85150, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147883) = [(85148, 2), (85149, 2), (85150, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum731 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum732 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum733 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum731 (mem425 Elkies28.K28Z037.datum731 hm0) ⟨85148, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum732 (mem425 Elkies28.K28Z037.datum732 hm1) ⟨85149, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum733 (mem425 Elkies28.K28Z037.datum733 hm2) ⟨85150, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147883

namespace Row147884
local instance : Fact (Nat.Prime 1092757) := ⟨Elkies28.K28Z037.datum740.prime⟩
noncomputable def split : SplitData 1092757 where
  t0 := Elkies28.K28Z037.datum740.translatedRoot
  t1 := Elkies28.K28Z037.datum741.translatedRoot
  t2 := Elkies28.K28Z037.datum742.translatedRoot
  exponent := Elkies28.K28Z037.datum740.exponent
  root0 := Elkies28.K28Z037.datum740.root
  root1 := Elkies28.K28Z037.datum741.root
  root2 := Elkies28.K28Z037.datum742.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147884)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85157, by decide⟩ ⟨85158, by decide⟩ ⟨85159, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147884) = [(85157, 2), (85158, 2), (85159, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum740 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum741 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum742 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum740 (mem425 Elkies28.K28Z037.datum740 hm0) ⟨85157, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum741 (mem425 Elkies28.K28Z037.datum741 hm1) ⟨85158, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum742 (mem425 Elkies28.K28Z037.datum742 hm2) ⟨85159, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147884

namespace Row147885
local instance : Fact (Nat.Prime 1092853) := ⟨Elkies28.K28Z037.datum746.prime⟩
noncomputable def split : SplitData 1092853 where
  t0 := Elkies28.K28Z037.datum746.translatedRoot
  t1 := Elkies28.K28Z037.datum747.translatedRoot
  t2 := Elkies28.K28Z037.datum748.translatedRoot
  exponent := Elkies28.K28Z037.datum746.exponent
  root0 := Elkies28.K28Z037.datum746.root
  root1 := Elkies28.K28Z037.datum747.root
  root2 := Elkies28.K28Z037.datum748.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147885)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85163, by decide⟩ ⟨85164, by decide⟩ ⟨85165, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147885) = [(85163, 2), (85164, 2), (85165, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum746 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum747 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum748 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum746 (mem425 Elkies28.K28Z037.datum746 hm0) ⟨85163, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum747 (mem425 Elkies28.K28Z037.datum747 hm1) ⟨85164, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum748 (mem425 Elkies28.K28Z037.datum748 hm2) ⟨85165, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147885

namespace Row147886
local instance : Fact (Nat.Prime 1092893) := ⟨Elkies28.K28Z037.datum749.prime⟩
noncomputable def split : SplitData 1092893 where
  t0 := Elkies28.K28Z037.datum749.translatedRoot
  t1 := Elkies28.K28Z037.datum750.translatedRoot
  t2 := Elkies28.K28Z037.datum751.translatedRoot
  exponent := Elkies28.K28Z037.datum749.exponent
  root0 := Elkies28.K28Z037.datum749.root
  root1 := Elkies28.K28Z037.datum750.root
  root2 := Elkies28.K28Z037.datum751.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147886)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85166, by decide⟩ ⟨85167, by decide⟩ ⟨85168, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147886) = [(85166, 2), (85167, 2), (85168, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum749 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum750 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum751 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum749 (mem425 Elkies28.K28Z037.datum749 hm0) ⟨85166, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum750 (mem425 Elkies28.K28Z037.datum750 hm1) ⟨85167, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum751 (mem425 Elkies28.K28Z037.datum751 hm2) ⟨85168, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147886

namespace Row147887
local instance : Fact (Nat.Prime 1092929) := ⟨Elkies28.K28Z037.datum754.prime⟩
noncomputable def split : SplitData 1092929 where
  t0 := Elkies28.K28Z037.datum754.translatedRoot
  t1 := Elkies28.K28Z037.datum755.translatedRoot
  t2 := Elkies28.K28Z037.datum756.translatedRoot
  exponent := Elkies28.K28Z037.datum754.exponent
  root0 := Elkies28.K28Z037.datum754.root
  root1 := Elkies28.K28Z037.datum755.root
  root2 := Elkies28.K28Z037.datum756.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147887)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85171, by decide⟩ ⟨85172, by decide⟩ ⟨85173, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147887) = [(85171, 2), (85172, 2), (85173, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum754 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum755 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum756 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum754 (mem425 Elkies28.K28Z037.datum754 hm0) ⟨85171, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum755 (mem425 Elkies28.K28Z037.datum755 hm1) ⟨85172, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum756 (mem425 Elkies28.K28Z037.datum756 hm2) ⟨85173, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147887

namespace Row147888
local instance : Fact (Nat.Prime 1092961) := ⟨Elkies28.K28Z037.datum757.prime⟩
noncomputable def split : SplitData 1092961 where
  t0 := Elkies28.K28Z037.datum757.translatedRoot
  t1 := Elkies28.K28Z037.datum758.translatedRoot
  t2 := Elkies28.K28Z037.datum759.translatedRoot
  exponent := Elkies28.K28Z037.datum757.exponent
  root0 := Elkies28.K28Z037.datum757.root
  root1 := Elkies28.K28Z037.datum758.root
  root2 := Elkies28.K28Z037.datum759.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147888)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85174, by decide⟩ ⟨85175, by decide⟩ ⟨85176, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147888) = [(85174, 2), (85175, 2), (85176, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum757 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum758 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum759 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum757 (mem425 Elkies28.K28Z037.datum757 hm0) ⟨85174, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum758 (mem425 Elkies28.K28Z037.datum758 hm1) ⟨85175, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum759 (mem425 Elkies28.K28Z037.datum759 hm2) ⟨85176, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147888

namespace Row147889
local instance : Fact (Nat.Prime 1092991) := ⟨Elkies28.K28Z037.datum760.prime⟩
noncomputable def split : SplitData 1092991 where
  t0 := Elkies28.K28Z037.datum760.translatedRoot
  t1 := Elkies28.K28Z037.datum761.translatedRoot
  t2 := Elkies28.K28Z037.datum762.translatedRoot
  exponent := Elkies28.K28Z037.datum760.exponent
  root0 := Elkies28.K28Z037.datum760.root
  root1 := Elkies28.K28Z037.datum761.root
  root2 := Elkies28.K28Z037.datum762.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147889)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85177, by decide⟩ ⟨85178, by decide⟩ ⟨85179, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147889) = [(85177, 2), (85178, 2), (85179, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum760 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum761 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum762 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum760 (mem425 Elkies28.K28Z037.datum760 hm0) ⟨85177, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum761 (mem425 Elkies28.K28Z037.datum761 hm1) ⟨85178, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum762 (mem425 Elkies28.K28Z037.datum762 hm2) ⟨85179, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147889

namespace Row147890
local instance : Fact (Nat.Prime 1093087) := ⟨Elkies28.K28Z037.datum767.prime⟩
noncomputable def split : SplitData 1093087 where
  t0 := Elkies28.K28Z037.datum767.translatedRoot
  t1 := Elkies28.K28Z037.datum768.translatedRoot
  t2 := Elkies28.K28Z037.datum769.translatedRoot
  exponent := Elkies28.K28Z037.datum767.exponent
  root0 := Elkies28.K28Z037.datum767.root
  root1 := Elkies28.K28Z037.datum768.root
  root2 := Elkies28.K28Z037.datum769.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147890)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85184, by decide⟩ ⟨85185, by decide⟩ ⟨85186, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147890) = [(85184, 2), (85185, 2), (85186, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum767 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum768 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum769 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum767 (mem425 Elkies28.K28Z037.datum767 hm0) ⟨85184, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum768 (mem425 Elkies28.K28Z037.datum768 hm1) ⟨85185, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum769 (mem425 Elkies28.K28Z037.datum769 hm2) ⟨85186, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147890

namespace Row147891
local instance : Fact (Nat.Prime 1093129) := ⟨Elkies28.K28Z037.datum771.prime⟩
noncomputable def split : SplitData 1093129 where
  t0 := Elkies28.K28Z037.datum771.translatedRoot
  t1 := Elkies28.K28Z037.datum772.translatedRoot
  t2 := Elkies28.K28Z037.datum773.translatedRoot
  exponent := Elkies28.K28Z037.datum771.exponent
  root0 := Elkies28.K28Z037.datum771.root
  root1 := Elkies28.K28Z037.datum772.root
  root2 := Elkies28.K28Z037.datum773.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147891)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85188, by decide⟩ ⟨85189, by decide⟩ ⟨85190, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147891) = [(85188, 2), (85189, 2), (85190, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum771 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum772 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum773 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum771 (mem425 Elkies28.K28Z037.datum771 hm0) ⟨85188, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum772 (mem425 Elkies28.K28Z037.datum772 hm1) ⟨85189, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum773 (mem425 Elkies28.K28Z037.datum773 hm2) ⟨85190, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147891

namespace Row147892
local instance : Fact (Nat.Prime 1093237) := ⟨Elkies28.K28Z037.datum780.prime⟩
noncomputable def split : SplitData 1093237 where
  t0 := Elkies28.K28Z037.datum780.translatedRoot
  t1 := Elkies28.K28Z037.datum781.translatedRoot
  t2 := Elkies28.K28Z037.datum782.translatedRoot
  exponent := Elkies28.K28Z037.datum780.exponent
  root0 := Elkies28.K28Z037.datum780.root
  root1 := Elkies28.K28Z037.datum781.root
  root2 := Elkies28.K28Z037.datum782.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147892)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85197, by decide⟩ ⟨85198, by decide⟩ ⟨85199, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147892) = [(85197, 2), (85198, 2), (85199, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum780 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum781 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum782 ∈ Elkies28.K28C425.rawData := by simp [Elkies28.K28C425.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum780 (mem425 Elkies28.K28Z037.datum780 hm0) ⟨85197, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum781 (mem425 Elkies28.K28Z037.datum781 hm1) ⟨85198, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum782 (mem425 Elkies28.K28Z037.datum782 hm2) ⟨85199, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147892

namespace Row147893
local instance : Fact (Nat.Prime 1093357) := ⟨Elkies28.K28Z037.datum789.prime⟩
noncomputable def split : SplitData 1093357 where
  t0 := Elkies28.K28Z037.datum789.translatedRoot
  t1 := Elkies28.K28Z037.datum790.translatedRoot
  t2 := Elkies28.K28Z037.datum791.translatedRoot
  exponent := Elkies28.K28Z037.datum789.exponent
  root0 := Elkies28.K28Z037.datum789.root
  root1 := Elkies28.K28Z037.datum790.root
  root2 := Elkies28.K28Z037.datum791.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147893)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85206, by decide⟩ ⟨85207, by decide⟩ ⟨85208, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147893) = [(85206, 2), (85207, 2), (85208, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum789 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum790 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum791 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum789 (mem426 Elkies28.K28Z037.datum789 hm0) ⟨85206, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum790 (mem426 Elkies28.K28Z037.datum790 hm1) ⟨85207, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum791 (mem426 Elkies28.K28Z037.datum791 hm2) ⟨85208, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147893

namespace Row147894
local instance : Fact (Nat.Prime 1093427) := ⟨Elkies28.K28Z037.datum796.prime⟩
noncomputable def split : SplitData 1093427 where
  t0 := Elkies28.K28Z037.datum796.translatedRoot
  t1 := Elkies28.K28Z037.datum797.translatedRoot
  t2 := Elkies28.K28Z037.datum798.translatedRoot
  exponent := Elkies28.K28Z037.datum796.exponent
  root0 := Elkies28.K28Z037.datum796.root
  root1 := Elkies28.K28Z037.datum797.root
  root2 := Elkies28.K28Z037.datum798.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147894)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85213, by decide⟩ ⟨85214, by decide⟩ ⟨85215, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147894) = [(85213, 2), (85214, 2), (85215, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum796 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum797 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum798 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum796 (mem426 Elkies28.K28Z037.datum796 hm0) ⟨85213, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum797 (mem426 Elkies28.K28Z037.datum797 hm1) ⟨85214, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum798 (mem426 Elkies28.K28Z037.datum798 hm2) ⟨85215, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147894

namespace Row147895
local instance : Fact (Nat.Prime 1093553) := ⟨Elkies28.K28Z037.datum804.prime⟩
noncomputable def split : SplitData 1093553 where
  t0 := Elkies28.K28Z037.datum804.translatedRoot
  t1 := Elkies28.K28Z037.datum805.translatedRoot
  t2 := Elkies28.K28Z037.datum806.translatedRoot
  exponent := Elkies28.K28Z037.datum804.exponent
  root0 := Elkies28.K28Z037.datum804.root
  root1 := Elkies28.K28Z037.datum805.root
  root2 := Elkies28.K28Z037.datum806.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147895)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85221, by decide⟩ ⟨85222, by decide⟩ ⟨85223, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147895) = [(85221, 2), (85222, 2), (85223, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum804 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum805 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum806 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum804 (mem426 Elkies28.K28Z037.datum804 hm0) ⟨85221, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum805 (mem426 Elkies28.K28Z037.datum805 hm1) ⟨85222, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum806 (mem426 Elkies28.K28Z037.datum806 hm2) ⟨85223, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147895

namespace Row147896
local instance : Fact (Nat.Prime 1093679) := ⟨Elkies28.K28Z037.datum814.prime⟩
noncomputable def split : SplitData 1093679 where
  t0 := Elkies28.K28Z037.datum814.translatedRoot
  t1 := Elkies28.K28Z037.datum815.translatedRoot
  t2 := Elkies28.K28Z037.datum816.translatedRoot
  exponent := Elkies28.K28Z037.datum814.exponent
  root0 := Elkies28.K28Z037.datum814.root
  root1 := Elkies28.K28Z037.datum815.root
  root2 := Elkies28.K28Z037.datum816.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147896)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85231, by decide⟩ ⟨85232, by decide⟩ ⟨85233, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147896) = [(85231, 2), (85232, 2), (85233, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum814 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum815 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum816 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum814 (mem426 Elkies28.K28Z037.datum814 hm0) ⟨85231, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum815 (mem426 Elkies28.K28Z037.datum815 hm1) ⟨85232, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum816 (mem426 Elkies28.K28Z037.datum816 hm2) ⟨85233, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147896

namespace Row147897
local instance : Fact (Nat.Prime 1093907) := ⟨Elkies28.K28Z037.datum829.prime⟩
noncomputable def split : SplitData 1093907 where
  t0 := Elkies28.K28Z037.datum829.translatedRoot
  t1 := Elkies28.K28Z037.datum830.translatedRoot
  t2 := Elkies28.K28Z037.datum831.translatedRoot
  exponent := Elkies28.K28Z037.datum829.exponent
  root0 := Elkies28.K28Z037.datum829.root
  root1 := Elkies28.K28Z037.datum830.root
  root2 := Elkies28.K28Z037.datum831.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147897)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85246, by decide⟩ ⟨85247, by decide⟩ ⟨85248, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147897) = [(85246, 2), (85247, 2), (85248, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum829 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum830 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum831 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum829 (mem426 Elkies28.K28Z037.datum829 hm0) ⟨85246, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum830 (mem426 Elkies28.K28Z037.datum830 hm1) ⟨85247, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum831 (mem426 Elkies28.K28Z037.datum831 hm2) ⟨85248, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147897

namespace Row147898
local instance : Fact (Nat.Prime 1093951) := ⟨Elkies28.K28Z037.datum834.prime⟩
noncomputable def split : SplitData 1093951 where
  t0 := Elkies28.K28Z037.datum834.translatedRoot
  t1 := Elkies28.K28Z037.datum835.translatedRoot
  t2 := Elkies28.K28Z037.datum836.translatedRoot
  exponent := Elkies28.K28Z037.datum834.exponent
  root0 := Elkies28.K28Z037.datum834.root
  root1 := Elkies28.K28Z037.datum835.root
  root2 := Elkies28.K28Z037.datum836.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147898)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85251, by decide⟩ ⟨85252, by decide⟩ ⟨85253, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147898) = [(85251, 2), (85252, 2), (85253, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum834 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum835 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum836 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum834 (mem426 Elkies28.K28Z037.datum834 hm0) ⟨85251, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum835 (mem426 Elkies28.K28Z037.datum835 hm1) ⟨85252, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum836 (mem426 Elkies28.K28Z037.datum836 hm2) ⟨85253, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147898

namespace Row147899
local instance : Fact (Nat.Prime 1093997) := ⟨Elkies28.K28Z037.datum840.prime⟩
noncomputable def split : SplitData 1093997 where
  t0 := Elkies28.K28Z037.datum840.translatedRoot
  t1 := Elkies28.K28Z037.datum841.translatedRoot
  t2 := Elkies28.K28Z037.datum842.translatedRoot
  exponent := Elkies28.K28Z037.datum840.exponent
  root0 := Elkies28.K28Z037.datum840.root
  root1 := Elkies28.K28Z037.datum841.root
  root2 := Elkies28.K28Z037.datum842.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147899)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85257, by decide⟩ ⟨85258, by decide⟩ ⟨85259, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147899) = [(85257, 2), (85258, 2), (85259, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum840 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum841 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum842 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum840 (mem426 Elkies28.K28Z037.datum840 hm0) ⟨85257, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum841 (mem426 Elkies28.K28Z037.datum841 hm1) ⟨85258, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum842 (mem426 Elkies28.K28Z037.datum842 hm2) ⟨85259, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147899

namespace Row147900
local instance : Fact (Nat.Prime 1094089) := ⟨Elkies28.K28Z037.datum850.prime⟩
noncomputable def split : SplitData 1094089 where
  t0 := Elkies28.K28Z037.datum850.translatedRoot
  t1 := Elkies28.K28Z037.datum851.translatedRoot
  t2 := Elkies28.K28Z037.datum852.translatedRoot
  exponent := Elkies28.K28Z037.datum850.exponent
  root0 := Elkies28.K28Z037.datum850.root
  root1 := Elkies28.K28Z037.datum851.root
  root2 := Elkies28.K28Z037.datum852.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147900)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85267, by decide⟩ ⟨85268, by decide⟩ ⟨85269, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147900) = [(85267, 2), (85268, 2), (85269, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum850 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum851 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum852 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum850 (mem426 Elkies28.K28Z037.datum850 hm0) ⟨85267, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum851 (mem426 Elkies28.K28Z037.datum851 hm1) ⟨85268, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum852 (mem426 Elkies28.K28Z037.datum852 hm2) ⟨85269, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147900

namespace Row147901
local instance : Fact (Nat.Prime 1094101) := ⟨Elkies28.K28Z037.datum853.prime⟩
noncomputable def split : SplitData 1094101 where
  t0 := Elkies28.K28Z037.datum853.translatedRoot
  t1 := Elkies28.K28Z037.datum854.translatedRoot
  t2 := Elkies28.K28Z037.datum855.translatedRoot
  exponent := Elkies28.K28Z037.datum853.exponent
  root0 := Elkies28.K28Z037.datum853.root
  root1 := Elkies28.K28Z037.datum854.root
  root2 := Elkies28.K28Z037.datum855.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147901)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85270, by decide⟩ ⟨85271, by decide⟩ ⟨85272, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147901) = [(85270, 2), (85271, 2), (85272, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum853 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum854 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum855 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum853 (mem426 Elkies28.K28Z037.datum853 hm0) ⟨85270, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum854 (mem426 Elkies28.K28Z037.datum854 hm1) ⟨85271, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum855 (mem426 Elkies28.K28Z037.datum855 hm2) ⟨85272, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147901

namespace Row147902
local instance : Fact (Nat.Prime 1094293) := ⟨Elkies28.K28Z037.datum863.prime⟩
noncomputable def split : SplitData 1094293 where
  t0 := Elkies28.K28Z037.datum863.translatedRoot
  t1 := Elkies28.K28Z037.datum864.translatedRoot
  t2 := Elkies28.K28Z037.datum865.translatedRoot
  exponent := Elkies28.K28Z037.datum863.exponent
  root0 := Elkies28.K28Z037.datum863.root
  root1 := Elkies28.K28Z037.datum864.root
  root2 := Elkies28.K28Z037.datum865.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147902)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85280, by decide⟩ ⟨85281, by decide⟩ ⟨85282, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147902) = [(85280, 2), (85281, 2), (85282, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum863 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum864 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum865 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum863 (mem426 Elkies28.K28Z037.datum863 hm0) ⟨85280, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum864 (mem426 Elkies28.K28Z037.datum864 hm1) ⟨85281, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum865 (mem426 Elkies28.K28Z037.datum865 hm2) ⟨85282, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147902

namespace Row147903
local instance : Fact (Nat.Prime 1094371) := ⟨Elkies28.K28Z037.datum868.prime⟩
noncomputable def split : SplitData 1094371 where
  t0 := Elkies28.K28Z037.datum868.translatedRoot
  t1 := Elkies28.K28Z037.datum869.translatedRoot
  t2 := Elkies28.K28Z037.datum870.translatedRoot
  exponent := Elkies28.K28Z037.datum868.exponent
  root0 := Elkies28.K28Z037.datum868.root
  root1 := Elkies28.K28Z037.datum869.root
  root2 := Elkies28.K28Z037.datum870.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147903)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85285, by decide⟩ ⟨85286, by decide⟩ ⟨85287, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147903) = [(85285, 2), (85286, 2), (85287, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum868 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum869 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum870 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum868 (mem426 Elkies28.K28Z037.datum868 hm0) ⟨85285, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum869 (mem426 Elkies28.K28Z037.datum869 hm1) ⟨85286, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum870 (mem426 Elkies28.K28Z037.datum870 hm2) ⟨85287, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147903

namespace Row147904
local instance : Fact (Nat.Prime 1094407) := ⟨Elkies28.K28Z037.datum872.prime⟩
noncomputable def split : SplitData 1094407 where
  t0 := Elkies28.K28Z037.datum872.translatedRoot
  t1 := Elkies28.K28Z037.datum873.translatedRoot
  t2 := Elkies28.K28Z037.datum874.translatedRoot
  exponent := Elkies28.K28Z037.datum872.exponent
  root0 := Elkies28.K28Z037.datum872.root
  root1 := Elkies28.K28Z037.datum873.root
  root2 := Elkies28.K28Z037.datum874.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147904)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85289, by decide⟩ ⟨85290, by decide⟩ ⟨85291, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147904) = [(85289, 2), (85290, 2), (85291, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum872 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum873 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum874 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum872 (mem426 Elkies28.K28Z037.datum872 hm0) ⟨85289, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum873 (mem426 Elkies28.K28Z037.datum873 hm1) ⟨85290, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum874 (mem426 Elkies28.K28Z037.datum874 hm2) ⟨85291, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147904

namespace Row147905
local instance : Fact (Nat.Prime 1094453) := ⟨Elkies28.K28Z037.datum877.prime⟩
noncomputable def split : SplitData 1094453 where
  t0 := Elkies28.K28Z037.datum877.translatedRoot
  t1 := Elkies28.K28Z037.datum878.translatedRoot
  t2 := Elkies28.K28Z037.datum879.translatedRoot
  exponent := Elkies28.K28Z037.datum877.exponent
  root0 := Elkies28.K28Z037.datum877.root
  root1 := Elkies28.K28Z037.datum878.root
  root2 := Elkies28.K28Z037.datum879.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147905)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85294, by decide⟩ ⟨85295, by decide⟩ ⟨85296, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147905) = [(85294, 2), (85295, 2), (85296, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum877 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum878 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum879 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum877 (mem426 Elkies28.K28Z037.datum877 hm0) ⟨85294, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum878 (mem426 Elkies28.K28Z037.datum878 hm1) ⟨85295, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum879 (mem426 Elkies28.K28Z037.datum879 hm2) ⟨85296, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147905

namespace Row147906
local instance : Fact (Nat.Prime 1094531) := ⟨Elkies28.K28Z037.datum883.prime⟩
noncomputable def split : SplitData 1094531 where
  t0 := Elkies28.K28Z037.datum883.translatedRoot
  t1 := Elkies28.K28Z037.datum884.translatedRoot
  t2 := Elkies28.K28Z037.datum885.translatedRoot
  exponent := Elkies28.K28Z037.datum883.exponent
  root0 := Elkies28.K28Z037.datum883.root
  root1 := Elkies28.K28Z037.datum884.root
  root2 := Elkies28.K28Z037.datum885.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147906)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85300, by decide⟩ ⟨85301, by decide⟩ ⟨85302, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147906) = [(85300, 2), (85301, 2), (85302, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum883 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum884 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum885 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum883 (mem426 Elkies28.K28Z037.datum883 hm0) ⟨85300, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum884 (mem426 Elkies28.K28Z037.datum884 hm1) ⟨85301, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum885 (mem426 Elkies28.K28Z037.datum885 hm2) ⟨85302, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147906

namespace Row147907
local instance : Fact (Nat.Prime 1094549) := ⟨Elkies28.K28Z037.datum887.prime⟩
noncomputable def split : SplitData 1094549 where
  t0 := Elkies28.K28Z037.datum887.translatedRoot
  t1 := Elkies28.K28Z037.datum888.translatedRoot
  t2 := Elkies28.K28Z037.datum889.translatedRoot
  exponent := Elkies28.K28Z037.datum887.exponent
  root0 := Elkies28.K28Z037.datum887.root
  root1 := Elkies28.K28Z037.datum888.root
  root2 := Elkies28.K28Z037.datum889.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147907)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85304, by decide⟩ ⟨85305, by decide⟩ ⟨85306, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147907) = [(85304, 2), (85305, 2), (85306, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum887 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum888 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum889 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum887 (mem426 Elkies28.K28Z037.datum887 hm0) ⟨85304, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum888 (mem426 Elkies28.K28Z037.datum888 hm1) ⟨85305, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum889 (mem426 Elkies28.K28Z037.datum889 hm2) ⟨85306, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147907

namespace Row147908
local instance : Fact (Nat.Prime 1094573) := ⟨Elkies28.K28Z037.datum893.prime⟩
noncomputable def split : SplitData 1094573 where
  t0 := Elkies28.K28Z037.datum893.translatedRoot
  t1 := Elkies28.K28Z037.datum894.translatedRoot
  t2 := Elkies28.K28Z037.datum895.translatedRoot
  exponent := Elkies28.K28Z037.datum893.exponent
  root0 := Elkies28.K28Z037.datum893.root
  root1 := Elkies28.K28Z037.datum894.root
  root2 := Elkies28.K28Z037.datum895.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147908)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85310, by decide⟩ ⟨85311, by decide⟩ ⟨85312, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147908) = [(85310, 2), (85311, 2), (85312, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum893 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum894 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum895 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum893 (mem426 Elkies28.K28Z037.datum893 hm0) ⟨85310, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum894 (mem426 Elkies28.K28Z037.datum894 hm1) ⟨85311, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum895 (mem426 Elkies28.K28Z037.datum895 hm2) ⟨85312, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147908

namespace Row147909
local instance : Fact (Nat.Prime 1094629) := ⟨Elkies28.K28Z037.datum897.prime⟩
noncomputable def split : SplitData 1094629 where
  t0 := Elkies28.K28Z037.datum897.translatedRoot
  t1 := Elkies28.K28Z037.datum898.translatedRoot
  t2 := Elkies28.K28Z037.datum899.translatedRoot
  exponent := Elkies28.K28Z037.datum897.exponent
  root0 := Elkies28.K28Z037.datum897.root
  root1 := Elkies28.K28Z037.datum898.root
  root2 := Elkies28.K28Z037.datum899.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147909)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85314, by decide⟩ ⟨85315, by decide⟩ ⟨85316, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147909) = [(85314, 2), (85315, 2), (85316, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum897 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum898 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum899 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum897 (mem426 Elkies28.K28Z037.datum897 hm0) ⟨85314, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum898 (mem426 Elkies28.K28Z037.datum898 hm1) ⟨85315, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum899 (mem426 Elkies28.K28Z037.datum899 hm2) ⟨85316, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147909

namespace Row147910
local instance : Fact (Nat.Prime 1094669) := ⟨Elkies28.K28Z037.datum901.prime⟩
noncomputable def split : SplitData 1094669 where
  t0 := Elkies28.K28Z037.datum901.translatedRoot
  t1 := Elkies28.K28Z037.datum902.translatedRoot
  t2 := Elkies28.K28Z037.datum903.translatedRoot
  exponent := Elkies28.K28Z037.datum901.exponent
  root0 := Elkies28.K28Z037.datum901.root
  root1 := Elkies28.K28Z037.datum902.root
  root2 := Elkies28.K28Z037.datum903.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147910)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85318, by decide⟩ ⟨85319, by decide⟩ ⟨85320, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147910) = [(85318, 2), (85319, 2), (85320, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum901 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum902 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum903 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum901 (mem426 Elkies28.K28Z037.datum901 hm0) ⟨85318, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum902 (mem426 Elkies28.K28Z037.datum902 hm1) ⟨85319, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum903 (mem426 Elkies28.K28Z037.datum903 hm2) ⟨85320, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147910

namespace Row147911
local instance : Fact (Nat.Prime 1094773) := ⟨Elkies28.K28Z037.datum910.prime⟩
noncomputable def split : SplitData 1094773 where
  t0 := Elkies28.K28Z037.datum910.translatedRoot
  t1 := Elkies28.K28Z037.datum911.translatedRoot
  t2 := Elkies28.K28Z037.datum912.translatedRoot
  exponent := Elkies28.K28Z037.datum910.exponent
  root0 := Elkies28.K28Z037.datum910.root
  root1 := Elkies28.K28Z037.datum911.root
  root2 := Elkies28.K28Z037.datum912.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147911)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85327, by decide⟩ ⟨85328, by decide⟩ ⟨85329, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147911) = [(85327, 2), (85328, 2), (85329, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum910 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum911 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum912 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum910 (mem426 Elkies28.K28Z037.datum910 hm0) ⟨85327, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum911 (mem426 Elkies28.K28Z037.datum911 hm1) ⟨85328, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum912 (mem426 Elkies28.K28Z037.datum912 hm2) ⟨85329, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147911

namespace Row147912
local instance : Fact (Nat.Prime 1094843) := ⟨Elkies28.K28Z037.datum916.prime⟩
noncomputable def split : SplitData 1094843 where
  t0 := Elkies28.K28Z037.datum916.translatedRoot
  t1 := Elkies28.K28Z037.datum917.translatedRoot
  t2 := Elkies28.K28Z037.datum918.translatedRoot
  exponent := Elkies28.K28Z037.datum916.exponent
  root0 := Elkies28.K28Z037.datum916.root
  root1 := Elkies28.K28Z037.datum917.root
  root2 := Elkies28.K28Z037.datum918.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147912)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85333, by decide⟩ ⟨85334, by decide⟩ ⟨85335, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147912) = [(85333, 2), (85334, 2), (85335, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum916 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum917 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum918 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum916 (mem426 Elkies28.K28Z037.datum916 hm0) ⟨85333, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum917 (mem426 Elkies28.K28Z037.datum917 hm1) ⟨85334, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum918 (mem426 Elkies28.K28Z037.datum918 hm2) ⟨85335, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147912

namespace Row147913
local instance : Fact (Nat.Prime 1094983) := ⟨Elkies28.K28Z037.datum924.prime⟩
noncomputable def split : SplitData 1094983 where
  t0 := Elkies28.K28Z037.datum924.translatedRoot
  t1 := Elkies28.K28Z037.datum925.translatedRoot
  t2 := Elkies28.K28Z037.datum926.translatedRoot
  exponent := Elkies28.K28Z037.datum924.exponent
  root0 := Elkies28.K28Z037.datum924.root
  root1 := Elkies28.K28Z037.datum925.root
  root2 := Elkies28.K28Z037.datum926.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147913)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85341, by decide⟩ ⟨85342, by decide⟩ ⟨85343, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147913) = [(85341, 2), (85342, 2), (85343, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum924 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum925 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum926 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum924 (mem426 Elkies28.K28Z037.datum924 hm0) ⟨85341, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum925 (mem426 Elkies28.K28Z037.datum925 hm1) ⟨85342, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum926 (mem426 Elkies28.K28Z037.datum926 hm2) ⟨85343, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147913

namespace Row147914
local instance : Fact (Nat.Prime 1094999) := ⟨Elkies28.K28Z037.datum927.prime⟩
noncomputable def split : SplitData 1094999 where
  t0 := Elkies28.K28Z037.datum927.translatedRoot
  t1 := Elkies28.K28Z037.datum928.translatedRoot
  t2 := Elkies28.K28Z037.datum929.translatedRoot
  exponent := Elkies28.K28Z037.datum927.exponent
  root0 := Elkies28.K28Z037.datum927.root
  root1 := Elkies28.K28Z037.datum928.root
  root2 := Elkies28.K28Z037.datum929.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147914)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85344, by decide⟩ ⟨85345, by decide⟩ ⟨85346, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147914) = [(85344, 2), (85345, 2), (85346, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum927 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum928 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum929 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum927 (mem426 Elkies28.K28Z037.datum927 hm0) ⟨85344, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum928 (mem426 Elkies28.K28Z037.datum928 hm1) ⟨85345, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum929 (mem426 Elkies28.K28Z037.datum929 hm2) ⟨85346, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147914

namespace Row147915
local instance : Fact (Nat.Prime 1095043) := ⟨Elkies28.K28Z037.datum931.prime⟩
noncomputable def split : SplitData 1095043 where
  t0 := Elkies28.K28Z037.datum931.translatedRoot
  t1 := Elkies28.K28Z037.datum932.translatedRoot
  t2 := Elkies28.K28Z037.datum933.translatedRoot
  exponent := Elkies28.K28Z037.datum931.exponent
  root0 := Elkies28.K28Z037.datum931.root
  root1 := Elkies28.K28Z037.datum932.root
  root2 := Elkies28.K28Z037.datum933.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147915)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85348, by decide⟩ ⟨85349, by decide⟩ ⟨85350, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147915) = [(85348, 2), (85349, 2), (85350, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum931 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum932 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum933 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum931 (mem426 Elkies28.K28Z037.datum931 hm0) ⟨85348, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum932 (mem426 Elkies28.K28Z037.datum932 hm1) ⟨85349, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum933 (mem426 Elkies28.K28Z037.datum933 hm2) ⟨85350, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147915

namespace Row147916
local instance : Fact (Nat.Prime 1095049) := ⟨Elkies28.K28Z037.datum934.prime⟩
noncomputable def split : SplitData 1095049 where
  t0 := Elkies28.K28Z037.datum934.translatedRoot
  t1 := Elkies28.K28Z037.datum935.translatedRoot
  t2 := Elkies28.K28Z037.datum936.translatedRoot
  exponent := Elkies28.K28Z037.datum934.exponent
  root0 := Elkies28.K28Z037.datum934.root
  root1 := Elkies28.K28Z037.datum935.root
  root2 := Elkies28.K28Z037.datum936.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147916)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85351, by decide⟩ ⟨85352, by decide⟩ ⟨85353, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147916) = [(85351, 2), (85352, 2), (85353, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum934 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum935 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum936 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum934 (mem426 Elkies28.K28Z037.datum934 hm0) ⟨85351, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum935 (mem426 Elkies28.K28Z037.datum935 hm1) ⟨85352, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum936 (mem426 Elkies28.K28Z037.datum936 hm2) ⟨85353, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147916

namespace Row147917
local instance : Fact (Nat.Prime 1095067) := ⟨Elkies28.K28Z037.datum937.prime⟩
noncomputable def split : SplitData 1095067 where
  t0 := Elkies28.K28Z037.datum937.translatedRoot
  t1 := Elkies28.K28Z037.datum938.translatedRoot
  t2 := Elkies28.K28Z037.datum939.translatedRoot
  exponent := Elkies28.K28Z037.datum937.exponent
  root0 := Elkies28.K28Z037.datum937.root
  root1 := Elkies28.K28Z037.datum938.root
  root2 := Elkies28.K28Z037.datum939.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147917)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85354, by decide⟩ ⟨85355, by decide⟩ ⟨85356, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147917) = [(85354, 2), (85355, 2), (85356, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum937 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum938 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum939 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum937 (mem426 Elkies28.K28Z037.datum937 hm0) ⟨85354, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum938 (mem426 Elkies28.K28Z037.datum938 hm1) ⟨85355, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum939 (mem426 Elkies28.K28Z037.datum939 hm2) ⟨85356, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147917

namespace Row147918
local instance : Fact (Nat.Prime 1095169) := ⟨Elkies28.K28Z037.datum941.prime⟩
noncomputable def split : SplitData 1095169 where
  t0 := Elkies28.K28Z037.datum941.translatedRoot
  t1 := Elkies28.K28Z037.datum942.translatedRoot
  t2 := Elkies28.K28Z037.datum943.translatedRoot
  exponent := Elkies28.K28Z037.datum941.exponent
  root0 := Elkies28.K28Z037.datum941.root
  root1 := Elkies28.K28Z037.datum942.root
  root2 := Elkies28.K28Z037.datum943.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147918)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85358, by decide⟩ ⟨85359, by decide⟩ ⟨85360, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147918) = [(85358, 2), (85359, 2), (85360, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum941 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum942 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum943 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum941 (mem426 Elkies28.K28Z037.datum941 hm0) ⟨85358, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum942 (mem426 Elkies28.K28Z037.datum942 hm1) ⟨85359, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum943 (mem426 Elkies28.K28Z037.datum943 hm2) ⟨85360, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147918

namespace Row147919
local instance : Fact (Nat.Prime 1095433) := ⟨Elkies28.K28Z037.datum951.prime⟩
noncomputable def split : SplitData 1095433 where
  t0 := Elkies28.K28Z037.datum951.translatedRoot
  t1 := Elkies28.K28Z037.datum952.translatedRoot
  t2 := Elkies28.K28Z037.datum953.translatedRoot
  exponent := Elkies28.K28Z037.datum951.exponent
  root0 := Elkies28.K28Z037.datum951.root
  root1 := Elkies28.K28Z037.datum952.root
  root2 := Elkies28.K28Z037.datum953.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147919)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85368, by decide⟩ ⟨85369, by decide⟩ ⟨85370, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147919) = [(85368, 2), (85369, 2), (85370, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum951 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum952 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum953 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum951 (mem426 Elkies28.K28Z037.datum951 hm0) ⟨85368, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum952 (mem426 Elkies28.K28Z037.datum952 hm1) ⟨85369, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum953 (mem426 Elkies28.K28Z037.datum953 hm2) ⟨85370, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147919

namespace Row147920
local instance : Fact (Nat.Prime 1095541) := ⟨Elkies28.K28Z037.datum959.prime⟩
noncomputable def split : SplitData 1095541 where
  t0 := Elkies28.K28Z037.datum959.translatedRoot
  t1 := Elkies28.K28Z037.datum960.translatedRoot
  t2 := Elkies28.K28Z037.datum961.translatedRoot
  exponent := Elkies28.K28Z037.datum959.exponent
  root0 := Elkies28.K28Z037.datum959.root
  root1 := Elkies28.K28Z037.datum960.root
  root2 := Elkies28.K28Z037.datum961.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147920)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85376, by decide⟩ ⟨85377, by decide⟩ ⟨85378, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147920) = [(85376, 2), (85377, 2), (85378, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum959 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum960 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum961 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum959 (mem426 Elkies28.K28Z037.datum959 hm0) ⟨85376, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum960 (mem426 Elkies28.K28Z037.datum960 hm1) ⟨85377, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum961 (mem426 Elkies28.K28Z037.datum961 hm2) ⟨85378, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147920

namespace Row147921
local instance : Fact (Nat.Prime 1095551) := ⟨Elkies28.K28Z037.datum962.prime⟩
noncomputable def split : SplitData 1095551 where
  t0 := Elkies28.K28Z037.datum962.translatedRoot
  t1 := Elkies28.K28Z037.datum963.translatedRoot
  t2 := Elkies28.K28Z037.datum964.translatedRoot
  exponent := Elkies28.K28Z037.datum962.exponent
  root0 := Elkies28.K28Z037.datum962.root
  root1 := Elkies28.K28Z037.datum963.root
  root2 := Elkies28.K28Z037.datum964.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147921)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85379, by decide⟩ ⟨85380, by decide⟩ ⟨85381, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147921) = [(85379, 2), (85380, 2), (85381, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum962 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum963 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum964 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum962 (mem426 Elkies28.K28Z037.datum962 hm0) ⟨85379, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum963 (mem426 Elkies28.K28Z037.datum963 hm1) ⟨85380, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum964 (mem426 Elkies28.K28Z037.datum964 hm2) ⟨85381, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147921

namespace Row147922
local instance : Fact (Nat.Prime 1095691) := ⟨Elkies28.K28Z037.datum967.prime⟩
noncomputable def split : SplitData 1095691 where
  t0 := Elkies28.K28Z037.datum967.translatedRoot
  t1 := Elkies28.K28Z037.datum968.translatedRoot
  t2 := Elkies28.K28Z037.datum969.translatedRoot
  exponent := Elkies28.K28Z037.datum967.exponent
  root0 := Elkies28.K28Z037.datum967.root
  root1 := Elkies28.K28Z037.datum968.root
  root2 := Elkies28.K28Z037.datum969.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147922)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85384, by decide⟩ ⟨85385, by decide⟩ ⟨85386, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147922) = [(85384, 2), (85385, 2), (85386, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum967 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum968 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum969 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum967 (mem426 Elkies28.K28Z037.datum967 hm0) ⟨85384, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum968 (mem426 Elkies28.K28Z037.datum968 hm1) ⟨85385, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum969 (mem426 Elkies28.K28Z037.datum969 hm2) ⟨85386, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147922

namespace Row147923
local instance : Fact (Nat.Prime 1095719) := ⟨Elkies28.K28Z037.datum970.prime⟩
noncomputable def split : SplitData 1095719 where
  t0 := Elkies28.K28Z037.datum970.translatedRoot
  t1 := Elkies28.K28Z037.datum971.translatedRoot
  t2 := Elkies28.K28Z037.datum972.translatedRoot
  exponent := Elkies28.K28Z037.datum970.exponent
  root0 := Elkies28.K28Z037.datum970.root
  root1 := Elkies28.K28Z037.datum971.root
  root2 := Elkies28.K28Z037.datum972.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147923)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85387, by decide⟩ ⟨85388, by decide⟩ ⟨85389, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147923) = [(85387, 2), (85388, 2), (85389, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum970 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum971 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum972 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum970 (mem426 Elkies28.K28Z037.datum970 hm0) ⟨85387, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum971 (mem426 Elkies28.K28Z037.datum971 hm1) ⟨85388, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum972 (mem426 Elkies28.K28Z037.datum972 hm2) ⟨85389, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147923

namespace Row147924
local instance : Fact (Nat.Prime 1095791) := ⟨Elkies28.K28Z037.datum977.prime⟩
noncomputable def split : SplitData 1095791 where
  t0 := Elkies28.K28Z037.datum977.translatedRoot
  t1 := Elkies28.K28Z037.datum978.translatedRoot
  t2 := Elkies28.K28Z037.datum979.translatedRoot
  exponent := Elkies28.K28Z037.datum977.exponent
  root0 := Elkies28.K28Z037.datum977.root
  root1 := Elkies28.K28Z037.datum978.root
  root2 := Elkies28.K28Z037.datum979.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147924)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85394, by decide⟩ ⟨85395, by decide⟩ ⟨85396, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147924) = [(85394, 2), (85395, 2), (85396, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum977 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum978 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum979 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum977 (mem426 Elkies28.K28Z037.datum977 hm0) ⟨85394, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum978 (mem426 Elkies28.K28Z037.datum978 hm1) ⟨85395, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum979 (mem426 Elkies28.K28Z037.datum979 hm2) ⟨85396, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147924

namespace Row147925
local instance : Fact (Nat.Prime 1095793) := ⟨Elkies28.K28Z037.datum980.prime⟩
noncomputable def split : SplitData 1095793 where
  t0 := Elkies28.K28Z037.datum980.translatedRoot
  t1 := Elkies28.K28Z037.datum981.translatedRoot
  t2 := Elkies28.K28Z037.datum982.translatedRoot
  exponent := Elkies28.K28Z037.datum980.exponent
  root0 := Elkies28.K28Z037.datum980.root
  root1 := Elkies28.K28Z037.datum981.root
  root2 := Elkies28.K28Z037.datum982.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147925)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85397, by decide⟩ ⟨85398, by decide⟩ ⟨85399, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147925) = [(85397, 2), (85398, 2), (85399, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum980 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum981 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum982 ∈ Elkies28.K28C426.rawData := by simp [Elkies28.K28C426.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum980 (mem426 Elkies28.K28Z037.datum980 hm0) ⟨85397, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum981 (mem426 Elkies28.K28Z037.datum981 hm1) ⟨85398, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum982 (mem426 Elkies28.K28Z037.datum982 hm2) ⟨85399, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147925

namespace Row147926
local instance : Fact (Nat.Prime 1095859) := ⟨Elkies28.K28Z037.datum987.prime⟩
noncomputable def split : SplitData 1095859 where
  t0 := Elkies28.K28Z037.datum987.translatedRoot
  t1 := Elkies28.K28Z037.datum988.translatedRoot
  t2 := Elkies28.K28Z037.datum989.translatedRoot
  exponent := Elkies28.K28Z037.datum987.exponent
  root0 := Elkies28.K28Z037.datum987.root
  root1 := Elkies28.K28Z037.datum988.root
  root2 := Elkies28.K28Z037.datum989.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147926)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85404, by decide⟩ ⟨85405, by decide⟩ ⟨85406, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147926) = [(85404, 2), (85405, 2), (85406, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum987 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum988 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum989 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum987 (mem427 Elkies28.K28Z037.datum987 hm0) ⟨85404, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum988 (mem427 Elkies28.K28Z037.datum988 hm1) ⟨85405, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum989 (mem427 Elkies28.K28Z037.datum989 hm2) ⟨85406, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147926

namespace Row147927
local instance : Fact (Nat.Prime 1095947) := ⟨Elkies28.K28Z037.datum992.prime⟩
noncomputable def split : SplitData 1095947 where
  t0 := Elkies28.K28Z037.datum992.translatedRoot
  t1 := Elkies28.K28Z037.datum993.translatedRoot
  t2 := Elkies28.K28Z037.datum994.translatedRoot
  exponent := Elkies28.K28Z037.datum992.exponent
  root0 := Elkies28.K28Z037.datum992.root
  root1 := Elkies28.K28Z037.datum993.root
  root2 := Elkies28.K28Z037.datum994.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147927)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85409, by decide⟩ ⟨85410, by decide⟩ ⟨85411, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147927) = [(85409, 2), (85410, 2), (85411, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum992 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum993 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum994 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum992 (mem427 Elkies28.K28Z037.datum992 hm0) ⟨85409, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum993 (mem427 Elkies28.K28Z037.datum993 hm1) ⟨85410, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z037.datum994 (mem427 Elkies28.K28Z037.datum994 hm2) ⟨85411, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147927

namespace Row147928
local instance : Fact (Nat.Prime 1096057) := ⟨Elkies28.K28Z037.datum999.prime⟩
noncomputable def split : SplitData 1096057 where
  t0 := Elkies28.K28Z037.datum999.translatedRoot
  t1 := Elkies28.K28Z038.datum000.translatedRoot
  t2 := Elkies28.K28Z038.datum001.translatedRoot
  exponent := Elkies28.K28Z037.datum999.exponent
  root0 := Elkies28.K28Z037.datum999.root
  root1 := Elkies28.K28Z038.datum000.root
  root2 := Elkies28.K28Z038.datum001.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147928)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85416, by decide⟩ ⟨85417, by decide⟩ ⟨85418, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147928) = [(85416, 2), (85417, 2), (85418, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z037.datum999 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum000 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum001 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z037.datum999 (mem427 Elkies28.K28Z037.datum999 hm0) ⟨85416, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum000 (mem427 Elkies28.K28Z038.datum000 hm1) ⟨85417, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum001 (mem427 Elkies28.K28Z038.datum001 hm2) ⟨85418, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147928

namespace Row147929
local instance : Fact (Nat.Prime 1096061) := ⟨Elkies28.K28Z038.datum002.prime⟩
noncomputable def split : SplitData 1096061 where
  t0 := Elkies28.K28Z038.datum002.translatedRoot
  t1 := Elkies28.K28Z038.datum003.translatedRoot
  t2 := Elkies28.K28Z038.datum004.translatedRoot
  exponent := Elkies28.K28Z038.datum002.exponent
  root0 := Elkies28.K28Z038.datum002.root
  root1 := Elkies28.K28Z038.datum003.root
  root2 := Elkies28.K28Z038.datum004.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147929)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85419, by decide⟩ ⟨85420, by decide⟩ ⟨85421, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147929) = [(85419, 2), (85420, 2), (85421, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum002 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum003 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum004 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum002 (mem427 Elkies28.K28Z038.datum002 hm0) ⟨85419, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum003 (mem427 Elkies28.K28Z038.datum003 hm1) ⟨85420, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum004 (mem427 Elkies28.K28Z038.datum004 hm2) ⟨85421, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147929

namespace Row147930
local instance : Fact (Nat.Prime 1096097) := ⟨Elkies28.K28Z038.datum006.prime⟩
noncomputable def split : SplitData 1096097 where
  t0 := Elkies28.K28Z038.datum006.translatedRoot
  t1 := Elkies28.K28Z038.datum007.translatedRoot
  t2 := Elkies28.K28Z038.datum008.translatedRoot
  exponent := Elkies28.K28Z038.datum006.exponent
  root0 := Elkies28.K28Z038.datum006.root
  root1 := Elkies28.K28Z038.datum007.root
  root2 := Elkies28.K28Z038.datum008.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147930)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85423, by decide⟩ ⟨85424, by decide⟩ ⟨85425, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147930) = [(85423, 2), (85424, 2), (85425, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum006 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum007 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum008 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum006 (mem427 Elkies28.K28Z038.datum006 hm0) ⟨85423, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum007 (mem427 Elkies28.K28Z038.datum007 hm1) ⟨85424, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum008 (mem427 Elkies28.K28Z038.datum008 hm2) ⟨85425, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147930

namespace Row147931
local instance : Fact (Nat.Prime 1096163) := ⟨Elkies28.K28Z038.datum013.prime⟩
noncomputable def split : SplitData 1096163 where
  t0 := Elkies28.K28Z038.datum013.translatedRoot
  t1 := Elkies28.K28Z038.datum014.translatedRoot
  t2 := Elkies28.K28Z038.datum015.translatedRoot
  exponent := Elkies28.K28Z038.datum013.exponent
  root0 := Elkies28.K28Z038.datum013.root
  root1 := Elkies28.K28Z038.datum014.root
  root2 := Elkies28.K28Z038.datum015.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147931)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85430, by decide⟩ ⟨85431, by decide⟩ ⟨85432, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147931) = [(85430, 2), (85431, 2), (85432, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum013 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum014 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum015 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum013 (mem427 Elkies28.K28Z038.datum013 hm0) ⟨85430, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum014 (mem427 Elkies28.K28Z038.datum014 hm1) ⟨85431, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum015 (mem427 Elkies28.K28Z038.datum015 hm2) ⟨85432, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147931

namespace Row147932
local instance : Fact (Nat.Prime 1096267) := ⟨Elkies28.K28Z038.datum019.prime⟩
noncomputable def split : SplitData 1096267 where
  t0 := Elkies28.K28Z038.datum019.translatedRoot
  t1 := Elkies28.K28Z038.datum020.translatedRoot
  t2 := Elkies28.K28Z038.datum021.translatedRoot
  exponent := Elkies28.K28Z038.datum019.exponent
  root0 := Elkies28.K28Z038.datum019.root
  root1 := Elkies28.K28Z038.datum020.root
  root2 := Elkies28.K28Z038.datum021.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147932)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85436, by decide⟩ ⟨85437, by decide⟩ ⟨85438, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147932) = [(85436, 2), (85437, 2), (85438, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum019 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum020 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum021 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum019 (mem427 Elkies28.K28Z038.datum019 hm0) ⟨85436, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum020 (mem427 Elkies28.K28Z038.datum020 hm1) ⟨85437, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum021 (mem427 Elkies28.K28Z038.datum021 hm2) ⟨85438, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147932

namespace Row147933
local instance : Fact (Nat.Prime 1096351) := ⟨Elkies28.K28Z038.datum025.prime⟩
noncomputable def split : SplitData 1096351 where
  t0 := Elkies28.K28Z038.datum025.translatedRoot
  t1 := Elkies28.K28Z038.datum026.translatedRoot
  t2 := Elkies28.K28Z038.datum027.translatedRoot
  exponent := Elkies28.K28Z038.datum025.exponent
  root0 := Elkies28.K28Z038.datum025.root
  root1 := Elkies28.K28Z038.datum026.root
  root2 := Elkies28.K28Z038.datum027.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147933)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85442, by decide⟩ ⟨85443, by decide⟩ ⟨85444, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147933) = [(85442, 2), (85443, 2), (85444, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum025 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum026 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum027 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum025 (mem427 Elkies28.K28Z038.datum025 hm0) ⟨85442, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum026 (mem427 Elkies28.K28Z038.datum026 hm1) ⟨85443, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum027 (mem427 Elkies28.K28Z038.datum027 hm2) ⟨85444, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147933

namespace Row147934
local instance : Fact (Nat.Prime 1096373) := ⟨Elkies28.K28Z038.datum028.prime⟩
noncomputable def split : SplitData 1096373 where
  t0 := Elkies28.K28Z038.datum028.translatedRoot
  t1 := Elkies28.K28Z038.datum029.translatedRoot
  t2 := Elkies28.K28Z038.datum030.translatedRoot
  exponent := Elkies28.K28Z038.datum028.exponent
  root0 := Elkies28.K28Z038.datum028.root
  root1 := Elkies28.K28Z038.datum029.root
  root2 := Elkies28.K28Z038.datum030.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147934)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85445, by decide⟩ ⟨85446, by decide⟩ ⟨85447, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147934) = [(85445, 2), (85446, 2), (85447, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum028 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum029 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum030 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum028 (mem427 Elkies28.K28Z038.datum028 hm0) ⟨85445, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum029 (mem427 Elkies28.K28Z038.datum029 hm1) ⟨85446, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum030 (mem427 Elkies28.K28Z038.datum030 hm2) ⟨85447, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147934

namespace Row147935
local instance : Fact (Nat.Prime 1096423) := ⟨Elkies28.K28Z038.datum033.prime⟩
noncomputable def split : SplitData 1096423 where
  t0 := Elkies28.K28Z038.datum033.translatedRoot
  t1 := Elkies28.K28Z038.datum034.translatedRoot
  t2 := Elkies28.K28Z038.datum035.translatedRoot
  exponent := Elkies28.K28Z038.datum033.exponent
  root0 := Elkies28.K28Z038.datum033.root
  root1 := Elkies28.K28Z038.datum034.root
  root2 := Elkies28.K28Z038.datum035.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147935)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85450, by decide⟩ ⟨85451, by decide⟩ ⟨85452, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147935) = [(85450, 2), (85451, 2), (85452, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum033 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum034 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum035 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum033 (mem427 Elkies28.K28Z038.datum033 hm0) ⟨85450, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum034 (mem427 Elkies28.K28Z038.datum034 hm1) ⟨85451, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum035 (mem427 Elkies28.K28Z038.datum035 hm2) ⟨85452, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147935

namespace Row147936
local instance : Fact (Nat.Prime 1096477) := ⟨Elkies28.K28Z038.datum036.prime⟩
noncomputable def split : SplitData 1096477 where
  t0 := Elkies28.K28Z038.datum036.translatedRoot
  t1 := Elkies28.K28Z038.datum037.translatedRoot
  t2 := Elkies28.K28Z038.datum038.translatedRoot
  exponent := Elkies28.K28Z038.datum036.exponent
  root0 := Elkies28.K28Z038.datum036.root
  root1 := Elkies28.K28Z038.datum037.root
  root2 := Elkies28.K28Z038.datum038.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147936)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85453, by decide⟩ ⟨85454, by decide⟩ ⟨85455, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147936) = [(85453, 2), (85454, 2), (85455, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum036 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum037 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum038 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum036 (mem427 Elkies28.K28Z038.datum036 hm0) ⟨85453, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum037 (mem427 Elkies28.K28Z038.datum037 hm1) ⟨85454, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum038 (mem427 Elkies28.K28Z038.datum038 hm2) ⟨85455, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147936

namespace Row147937
local instance : Fact (Nat.Prime 1096507) := ⟨Elkies28.K28Z038.datum041.prime⟩
noncomputable def split : SplitData 1096507 where
  t0 := Elkies28.K28Z038.datum041.translatedRoot
  t1 := Elkies28.K28Z038.datum042.translatedRoot
  t2 := Elkies28.K28Z038.datum043.translatedRoot
  exponent := Elkies28.K28Z038.datum041.exponent
  root0 := Elkies28.K28Z038.datum041.root
  root1 := Elkies28.K28Z038.datum042.root
  root2 := Elkies28.K28Z038.datum043.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147937)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85458, by decide⟩ ⟨85459, by decide⟩ ⟨85460, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147937) = [(85458, 2), (85459, 2), (85460, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum041 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum042 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum043 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum041 (mem427 Elkies28.K28Z038.datum041 hm0) ⟨85458, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum042 (mem427 Elkies28.K28Z038.datum042 hm1) ⟨85459, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum043 (mem427 Elkies28.K28Z038.datum043 hm2) ⟨85460, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147937

namespace Row147938
local instance : Fact (Nat.Prime 1096831) := ⟨Elkies28.K28Z038.datum053.prime⟩
noncomputable def split : SplitData 1096831 where
  t0 := Elkies28.K28Z038.datum053.translatedRoot
  t1 := Elkies28.K28Z038.datum054.translatedRoot
  t2 := Elkies28.K28Z038.datum055.translatedRoot
  exponent := Elkies28.K28Z038.datum053.exponent
  root0 := Elkies28.K28Z038.datum053.root
  root1 := Elkies28.K28Z038.datum054.root
  root2 := Elkies28.K28Z038.datum055.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147938)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85470, by decide⟩ ⟨85471, by decide⟩ ⟨85472, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147938) = [(85470, 2), (85471, 2), (85472, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum053 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum054 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum055 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum053 (mem427 Elkies28.K28Z038.datum053 hm0) ⟨85470, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum054 (mem427 Elkies28.K28Z038.datum054 hm1) ⟨85471, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum055 (mem427 Elkies28.K28Z038.datum055 hm2) ⟨85472, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147938

namespace Row147939
local instance : Fact (Nat.Prime 1096861) := ⟨Elkies28.K28Z038.datum058.prime⟩
noncomputable def split : SplitData 1096861 where
  t0 := Elkies28.K28Z038.datum058.translatedRoot
  t1 := Elkies28.K28Z038.datum059.translatedRoot
  t2 := Elkies28.K28Z038.datum060.translatedRoot
  exponent := Elkies28.K28Z038.datum058.exponent
  root0 := Elkies28.K28Z038.datum058.root
  root1 := Elkies28.K28Z038.datum059.root
  root2 := Elkies28.K28Z038.datum060.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147939)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85475, by decide⟩ ⟨85476, by decide⟩ ⟨85477, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147939) = [(85475, 2), (85476, 2), (85477, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum058 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum059 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum060 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum058 (mem427 Elkies28.K28Z038.datum058 hm0) ⟨85475, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum059 (mem427 Elkies28.K28Z038.datum059 hm1) ⟨85476, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum060 (mem427 Elkies28.K28Z038.datum060 hm2) ⟨85477, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147939

namespace Row147940
local instance : Fact (Nat.Prime 1096883) := ⟨Elkies28.K28Z038.datum061.prime⟩
noncomputable def split : SplitData 1096883 where
  t0 := Elkies28.K28Z038.datum061.translatedRoot
  t1 := Elkies28.K28Z038.datum062.translatedRoot
  t2 := Elkies28.K28Z038.datum063.translatedRoot
  exponent := Elkies28.K28Z038.datum061.exponent
  root0 := Elkies28.K28Z038.datum061.root
  root1 := Elkies28.K28Z038.datum062.root
  root2 := Elkies28.K28Z038.datum063.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147940)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85478, by decide⟩ ⟨85479, by decide⟩ ⟨85480, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147940) = [(85478, 2), (85479, 2), (85480, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum061 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum062 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum063 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum061 (mem427 Elkies28.K28Z038.datum061 hm0) ⟨85478, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum062 (mem427 Elkies28.K28Z038.datum062 hm1) ⟨85479, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum063 (mem427 Elkies28.K28Z038.datum063 hm2) ⟨85480, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147940

namespace Row147941
local instance : Fact (Nat.Prime 1097143) := ⟨Elkies28.K28Z038.datum075.prime⟩
noncomputable def split : SplitData 1097143 where
  t0 := Elkies28.K28Z038.datum075.translatedRoot
  t1 := Elkies28.K28Z038.datum076.translatedRoot
  t2 := Elkies28.K28Z038.datum077.translatedRoot
  exponent := Elkies28.K28Z038.datum075.exponent
  root0 := Elkies28.K28Z038.datum075.root
  root1 := Elkies28.K28Z038.datum076.root
  root2 := Elkies28.K28Z038.datum077.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147941)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85492, by decide⟩ ⟨85493, by decide⟩ ⟨85494, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147941) = [(85492, 2), (85493, 2), (85494, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum075 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum076 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum077 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum075 (mem427 Elkies28.K28Z038.datum075 hm0) ⟨85492, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum076 (mem427 Elkies28.K28Z038.datum076 hm1) ⟨85493, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum077 (mem427 Elkies28.K28Z038.datum077 hm2) ⟨85494, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147941

namespace Row147942
local instance : Fact (Nat.Prime 1097293) := ⟨Elkies28.K28Z038.datum084.prime⟩
noncomputable def split : SplitData 1097293 where
  t0 := Elkies28.K28Z038.datum084.translatedRoot
  t1 := Elkies28.K28Z038.datum085.translatedRoot
  t2 := Elkies28.K28Z038.datum086.translatedRoot
  exponent := Elkies28.K28Z038.datum084.exponent
  root0 := Elkies28.K28Z038.datum084.root
  root1 := Elkies28.K28Z038.datum085.root
  root2 := Elkies28.K28Z038.datum086.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147942)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85501, by decide⟩ ⟨85502, by decide⟩ ⟨85503, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147942) = [(85501, 2), (85502, 2), (85503, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum084 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum085 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum086 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum084 (mem427 Elkies28.K28Z038.datum084 hm0) ⟨85501, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum085 (mem427 Elkies28.K28Z038.datum085 hm1) ⟨85502, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum086 (mem427 Elkies28.K28Z038.datum086 hm2) ⟨85503, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147942

namespace Row147943
local instance : Fact (Nat.Prime 1097297) := ⟨Elkies28.K28Z038.datum087.prime⟩
noncomputable def split : SplitData 1097297 where
  t0 := Elkies28.K28Z038.datum087.translatedRoot
  t1 := Elkies28.K28Z038.datum088.translatedRoot
  t2 := Elkies28.K28Z038.datum089.translatedRoot
  exponent := Elkies28.K28Z038.datum087.exponent
  root0 := Elkies28.K28Z038.datum087.root
  root1 := Elkies28.K28Z038.datum088.root
  root2 := Elkies28.K28Z038.datum089.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147943)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85504, by decide⟩ ⟨85505, by decide⟩ ⟨85506, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147943) = [(85504, 2), (85505, 2), (85506, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum087 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum088 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum089 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum087 (mem427 Elkies28.K28Z038.datum087 hm0) ⟨85504, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum088 (mem427 Elkies28.K28Z038.datum088 hm1) ⟨85505, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum089 (mem427 Elkies28.K28Z038.datum089 hm2) ⟨85506, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147943

namespace Row147944
local instance : Fact (Nat.Prime 1097321) := ⟨Elkies28.K28Z038.datum090.prime⟩
noncomputable def split : SplitData 1097321 where
  t0 := Elkies28.K28Z038.datum090.translatedRoot
  t1 := Elkies28.K28Z038.datum091.translatedRoot
  t2 := Elkies28.K28Z038.datum092.translatedRoot
  exponent := Elkies28.K28Z038.datum090.exponent
  root0 := Elkies28.K28Z038.datum090.root
  root1 := Elkies28.K28Z038.datum091.root
  root2 := Elkies28.K28Z038.datum092.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147944)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85507, by decide⟩ ⟨85508, by decide⟩ ⟨85509, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147944) = [(85507, 2), (85508, 2), (85509, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum090 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum091 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum092 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum090 (mem427 Elkies28.K28Z038.datum090 hm0) ⟨85507, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum091 (mem427 Elkies28.K28Z038.datum091 hm1) ⟨85508, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum092 (mem427 Elkies28.K28Z038.datum092 hm2) ⟨85509, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147944

namespace Row147945
local instance : Fact (Nat.Prime 1097351) := ⟨Elkies28.K28Z038.datum094.prime⟩
noncomputable def split : SplitData 1097351 where
  t0 := Elkies28.K28Z038.datum094.translatedRoot
  t1 := Elkies28.K28Z038.datum095.translatedRoot
  t2 := Elkies28.K28Z038.datum096.translatedRoot
  exponent := Elkies28.K28Z038.datum094.exponent
  root0 := Elkies28.K28Z038.datum094.root
  root1 := Elkies28.K28Z038.datum095.root
  root2 := Elkies28.K28Z038.datum096.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147945)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85511, by decide⟩ ⟨85512, by decide⟩ ⟨85513, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147945) = [(85511, 2), (85512, 2), (85513, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum094 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum095 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum096 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum094 (mem427 Elkies28.K28Z038.datum094 hm0) ⟨85511, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum095 (mem427 Elkies28.K28Z038.datum095 hm1) ⟨85512, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum096 (mem427 Elkies28.K28Z038.datum096 hm2) ⟨85513, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147945

namespace Row147946
local instance : Fact (Nat.Prime 1097461) := ⟨Elkies28.K28Z038.datum103.prime⟩
noncomputable def split : SplitData 1097461 where
  t0 := Elkies28.K28Z038.datum103.translatedRoot
  t1 := Elkies28.K28Z038.datum104.translatedRoot
  t2 := Elkies28.K28Z038.datum105.translatedRoot
  exponent := Elkies28.K28Z038.datum103.exponent
  root0 := Elkies28.K28Z038.datum103.root
  root1 := Elkies28.K28Z038.datum104.root
  root2 := Elkies28.K28Z038.datum105.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147946)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85520, by decide⟩ ⟨85521, by decide⟩ ⟨85522, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147946) = [(85520, 2), (85521, 2), (85522, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum103 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum104 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum105 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum103 (mem427 Elkies28.K28Z038.datum103 hm0) ⟨85520, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum104 (mem427 Elkies28.K28Z038.datum104 hm1) ⟨85521, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum105 (mem427 Elkies28.K28Z038.datum105 hm2) ⟨85522, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147946

namespace Row147947
local instance : Fact (Nat.Prime 1097543) := ⟨Elkies28.K28Z038.datum109.prime⟩
noncomputable def split : SplitData 1097543 where
  t0 := Elkies28.K28Z038.datum109.translatedRoot
  t1 := Elkies28.K28Z038.datum110.translatedRoot
  t2 := Elkies28.K28Z038.datum111.translatedRoot
  exponent := Elkies28.K28Z038.datum109.exponent
  root0 := Elkies28.K28Z038.datum109.root
  root1 := Elkies28.K28Z038.datum110.root
  root2 := Elkies28.K28Z038.datum111.root
  ne01 := by decide
  ne02 := by decide
  ne12 := by decide

theorem done : ordinaryPi (FullData.A.row (rowFin 147947)) = 0 := by
  apply ordinaryPi_row_eq_zero_of_three ⟨85526, by decide⟩ ⟨85527, by decide⟩ ⟨85528, by decide⟩ 1 1 1
  · decide
  · decide
  · decide
  · change decode 131072 32 (FullData.rowCode 147947) = [(85526, 2), (85527, 2), (85528, 2)]
    decide +kernel
  · have hm0 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum109 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm1 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum110 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    have hm2 : Elkies28.K28Column.ofDatum Elkies28.K28Z038.datum111 ∈ Elkies28.K28C427.rawData := by simp [Elkies28.K28C427.rawData]
    rw [rawClass_ofDatum_of_mem Elkies28.K28Z038.datum109 (mem427 Elkies28.K28Z038.datum109 hm0) ⟨85526, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum110 (mem427 Elkies28.K28Z038.datum110 hm1) ⟨85527, by decide⟩ (by rfl),
      rawClass_ofDatum_of_mem Elkies28.K28Z038.datum111 (mem427 Elkies28.K28Z038.datum111 hm2) ⟨85528, by decide⟩ (by rfl)]
    exact split.class_relation

end Row147947

def part000 : List (Fin 149155) := [rowFin 147848, rowFin 147849, rowFin 147850, rowFin 147851, rowFin 147852, rowFin 147853, rowFin 147854, rowFin 147855, rowFin 147856, rowFin 147857]

def part001 : List (Fin 149155) := [rowFin 147858, rowFin 147859, rowFin 147860, rowFin 147861, rowFin 147862, rowFin 147863, rowFin 147864, rowFin 147865, rowFin 147866, rowFin 147867]

def part002 : List (Fin 149155) := [rowFin 147868, rowFin 147869, rowFin 147870, rowFin 147871, rowFin 147872, rowFin 147873, rowFin 147874, rowFin 147875, rowFin 147876, rowFin 147877]

def part003 : List (Fin 149155) := [rowFin 147878, rowFin 147879, rowFin 147880, rowFin 147881, rowFin 147882, rowFin 147883, rowFin 147884, rowFin 147885, rowFin 147886, rowFin 147887]

def part004 : List (Fin 149155) := [rowFin 147888, rowFin 147889, rowFin 147890, rowFin 147891, rowFin 147892, rowFin 147893, rowFin 147894, rowFin 147895, rowFin 147896, rowFin 147897]

def part005 : List (Fin 149155) := [rowFin 147898, rowFin 147899, rowFin 147900, rowFin 147901, rowFin 147902, rowFin 147903, rowFin 147904, rowFin 147905, rowFin 147906, rowFin 147907]

def part006 : List (Fin 149155) := [rowFin 147908, rowFin 147909, rowFin 147910, rowFin 147911, rowFin 147912, rowFin 147913, rowFin 147914, rowFin 147915, rowFin 147916, rowFin 147917]

def part007 : List (Fin 149155) := [rowFin 147918, rowFin 147919, rowFin 147920, rowFin 147921, rowFin 147922, rowFin 147923, rowFin 147924, rowFin 147925, rowFin 147926, rowFin 147927]

def part008 : List (Fin 149155) := [rowFin 147928, rowFin 147929, rowFin 147930, rowFin 147931, rowFin 147932, rowFin 147933, rowFin 147934, rowFin 147935, rowFin 147936, rowFin 147937]

def part009 : List (Fin 149155) := [rowFin 147938, rowFin 147939, rowFin 147940, rowFin 147941, rowFin 147942, rowFin 147943, rowFin 147944, rowFin 147945, rowFin 147946, rowFin 147947]

def indices : List (Fin 149155) := part000 ++ part001 ++ part002 ++ part003 ++ part004 ++ part005 ++ part006 ++ part007 ++ part008 ++ part009 ++ []

theorem proofs000 : part000.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147848.done (And.intro Row147849.done (And.intro Row147850.done (And.intro Row147851.done (And.intro Row147852.done (And.intro Row147853.done (And.intro Row147854.done (And.intro Row147855.done (And.intro Row147856.done (Row147857.done)))))))))

theorem proofs001 : part001.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147858.done (And.intro Row147859.done (And.intro Row147860.done (And.intro Row147861.done (And.intro Row147862.done (And.intro Row147863.done (And.intro Row147864.done (And.intro Row147865.done (And.intro Row147866.done (Row147867.done)))))))))

theorem proofs002 : part002.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147868.done (And.intro Row147869.done (And.intro Row147870.done (And.intro Row147871.done (And.intro Row147872.done (And.intro Row147873.done (And.intro Row147874.done (And.intro Row147875.done (And.intro Row147876.done (Row147877.done)))))))))

theorem proofs003 : part003.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147878.done (And.intro Row147879.done (And.intro Row147880.done (And.intro Row147881.done (And.intro Row147882.done (And.intro Row147883.done (And.intro Row147884.done (And.intro Row147885.done (And.intro Row147886.done (Row147887.done)))))))))

theorem proofs004 : part004.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147888.done (And.intro Row147889.done (And.intro Row147890.done (And.intro Row147891.done (And.intro Row147892.done (And.intro Row147893.done (And.intro Row147894.done (And.intro Row147895.done (And.intro Row147896.done (Row147897.done)))))))))

theorem proofs005 : part005.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147898.done (And.intro Row147899.done (And.intro Row147900.done (And.intro Row147901.done (And.intro Row147902.done (And.intro Row147903.done (And.intro Row147904.done (And.intro Row147905.done (And.intro Row147906.done (Row147907.done)))))))))

theorem proofs006 : part006.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147908.done (And.intro Row147909.done (And.intro Row147910.done (And.intro Row147911.done (And.intro Row147912.done (And.intro Row147913.done (And.intro Row147914.done (And.intro Row147915.done (And.intro Row147916.done (Row147917.done)))))))))

theorem proofs007 : part007.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147918.done (And.intro Row147919.done (And.intro Row147920.done (And.intro Row147921.done (And.intro Row147922.done (And.intro Row147923.done (And.intro Row147924.done (And.intro Row147925.done (And.intro Row147926.done (Row147927.done)))))))))

theorem proofs008 : part008.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147928.done (And.intro Row147929.done (And.intro Row147930.done (And.intro Row147931.done (And.intro Row147932.done (And.intro Row147933.done (And.intro Row147934.done (And.intro Row147935.done (And.intro Row147936.done (Row147937.done)))))))))

theorem proofs009 : part009.Forall (fun i => ordinaryPi (FullData.A.row i) = 0) := by
  exact And.intro Row147938.done (And.intro Row147939.done (And.intro Row147940.done (And.intro Row147941.done (And.intro Row147942.done (And.intro Row147943.done (And.intro Row147944.done (And.intro Row147945.done (And.intro Row147946.done (Row147947.done)))))))))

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
end Elkies28.ScalarShards.G143
